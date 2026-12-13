"""Reference implementation of the smoothing and rounding algorithm.

A subset is represented by an integer mask. The input to solve_rank is
a pair of rank functions. The input to solve is a pair of independence
tests. All calls occur in synchronous batches. This small-instance
implementation uses floating point, deliberately small samples, a
bit-mask matching DP, and a verified pilot basis routine. It omits
asymptotic depth cutoffs. Shortest augmentations guarantee exactness
even with approximate scores. Use only for small n.
"""
from collections import Counter
from functools import lru_cache
import random
from math import log, log1p

from cover import finish_plan
from exchange import items, mask_of, parallel
from intersection import Basis


def noise(rng):
    """A double-precision logistic perturbation with no infinite endpoints."""
    u = (rng.getrandbits(52) + 0.5) / (1 << 52)
    return log(u) - log1p(-u)


def order(c, xi, delta):
    # Stable ties favor the smaller label.
    return tuple(sorted(range(len(c)), key=lambda i: -c[i]-delta*xi[i]))


def _driver(plan, oracles, stats):
    """Only this routine calls an oracle. Deduplicate within each batch."""
    replies = None
    while True:
        try:
            batch = plan.send(replies)
        except StopIteration as stop:
            return stop.value
        q = dict.fromkeys(batch)
        if q:
            stats['rounds'] += 1
            stats['queries'] += len(q)
            stats['max_width'] = max(stats['max_width'], len(q))
        values = {(s, mask): oracles[s](mask) for s, mask in q}
        replies = [values[b] for b in batch]


def _as_independence(plan, rank_mode, cap=None):
    """Adapt a Boolean subroutine to a rank oracle or truncation."""
    got = None
    while True:
        try:
            requests = plan.send(got)
        except StopIteration as stop:
            return stop.value
        kept = [q for q in requests if cap is None or q[1].bit_count() <= cap]
        replies = iter((yield kept))
        got = []
        for _, x in requests:
            if cap is not None and x.bit_count() > cap:
                got.append(False)
            else:
                v = next(replies)
                got.append(v == x.bit_count() if rank_mode else bool(v))


def _prefixes(seq):
    P = 0
    for j in seq:
        P |= 1 << j
        yield P


def _basis_from_ranks(seq, ranks):
    last = B = 0
    for j, r in zip(seq, ranks):
        assert last <= r <= last + 1
        if r > last:
            B |= 1 << j
        last = r
    return B


def _residual(basis, side, C, live, b):
    """Return a residual basis or None if the size limit is exceeded."""
    if not live:
        return 0
    labels = tuple(items(live))
    blocks = [mask_of(labels[i:i+b]) for i in range(0, len(labels), b)]
    while True:
        reps = yield from parallel(basis.pick(side, C, X) for X in blocks)
        if any(B.bit_count() > b for B in reps):
            return None
        if len(reps) == 1:
            return reps[0]
        blocks = [reps[j] | reps[j+1] for j in range(0, len(reps)-1, 2)]
        if len(reps) % 2:
            blocks.append(reps[-1])


def _interval(basis, side, seq, old, C, F, b):
    """Use two rank-bounded calls at a node of the prefix recursion."""
    assert F.bit_count() <= b
    if not seq:
        return 0
    if len(seq) == 1:
        x = 1 << seq[0]
        return x if (yield [(side, C | F | x)])[0] else 0
    m = len(seq)//2
    U = mask_of(seq[:m])
    I = U & old
    F0 = yield from _residual(basis, side, C | I, F, b)
    assert F0 is not None
    Y0 = yield from _residual(basis, side, C | I | F0, U & ~old, b)
    if Y0 is None or (Y0 | F0).bit_count() > b:
        return None
    left, right = yield from parallel([
        _interval(basis, side, seq[:m], old, C | F0, F & ~F0, b),
        _interval(basis, side, seq[m:], old, C | I, F0 | Y0, b)])
    return None if left is None or right is None else (left | right)


def _update(basis, side, seq, old, stats):
    """Double the allowed prefix deficit until the update completes."""
    b = 1
    while True:
        B = yield from _interval(basis, side, seq, old, 0, 0, b)
        if B is not None:
            deficit = max(((P & B).bit_count() - (P & old).bit_count()
                          for P in _prefixes(seq)), default=0)
            assert deficit <= (B & ~old).bit_count()
            assert b <= max(1, 2*deficit)
            return B
        b *= 2
        stats['doublings'] += 1
        assert b <= 2*len(seq)


class Greedy:
    def __init__(self, n, rank_mode, stats, seed, audit):
        self.n = n
        self.rank_mode = rank_mode
        self.stats = stats
        self.primitive = Basis(n, random.Random(seed), stats)
        self.audit = audit

    def get(self, s, seq, r, old=None):
        self.stats['greedy'] += 1
        if self.rank_mode:
            ranks = yield [(s, P) for P in _prefixes(seq)]
            B = _basis_from_ranks(seq, (min(z, r) for z in ranks))
        elif old is None:
            plan = self.primitive.ordered(s, 0, seq, r)
            B = yield from _as_independence(plan, False, r)
        else:
            plan = _update(self.primitive, s, seq, old, self.stats)
            B = yield from _as_independence(plan, False, r)
        if old is not None:
            self.stats['updated'] += 1
            k = (B & ~old).bit_count()
            self.stats['changed'] += k
            self.stats['unchanged'] += (k == 0)
            self.stats['max_changes'] = max(self.stats['max_changes'], k)
        if self.audit is not None:
            self.audit(s, seq, r, B, old)
        return B

    def many(self, s, seqs, r, bases):
        # Equal orders give equal greedy bases. Preserve each old anchor
        # so every tested transition has a well-defined change count.
        jobs = list(zip(seqs, bases))
        unique = dict.fromkeys(jobs)
        results = yield from parallel(self.get(s, seq, r, old) for seq, old in unique)
        found = dict(zip(unique, results))
        return [found[j] for j in jobs]


def _sides(w, p):
    return [x-y for x, y in zip(w, p)], p


def block_end(steps, t, prepare):
    """Exclusive upper endpoint of batches updated at time t."""
    if not prepare:
        return t+1
    if not t or prepare == 'all':
        return steps
    return min(steps, t+(t & -t))


def _stage(greedy, r, rng, w, a, h, delta, steps, samples, prepare, shifted_order=None):
    """One accelerated stage using each noise batch for just one gradient."""
    n = len(a)
    mu = 1.0/(h*h*delta)
    S = 4.0/delta
    alpha = 1.0/(2*h)
    u = v = a
    vectors = [[tuple(noise(rng) for _ in range(n))
                for _ in range(samples*steps)] for _ in (0, 1)]
    store = [[None]*(samples*steps) for _ in (0, 1)]
    for t in range(steps):
        y = [(x + alpha*z)/(1+alpha) for x, z in zip(u, v)]
        costs = _sides(w, y)
        lo, hi = t*samples, block_end(steps, t, prepare)*samples
        seqs = [[(order(costs[s], xi, delta) if shifted_order is None
                  else shifted_order(s, costs[s], xi, delta))
                 for xi in vectors[s][lo:hi]] for s in (0, 1)]
        results = yield from parallel(greedy.many(s, seqs[s], r, store[s][lo:hi])
                                      for s in (0, 1))
        fractions = []
        for s in (0, 1):
            store[s][lo:hi] = results[s]
            # Never include any future sample in the current gradient.
            counts = Counter(i for B in results[s][:samples] for i in items(B))
            fractions.append([counts[j]/samples for j in range(n)])
        g = [fractions[1][j]-fractions[0][j]+mu*(y[j]-a[j]) for j in range(n)]
        u = [b-c/S for b, c in zip(y, g)]
        v = [(1-alpha)*x + alpha*(b-c/mu) for x, b, c in zip(v, y, g)]
    return u


def fit(n, seqs, bases):
    """Minimum empirical Hamming error. For small n use an exact subset DP.

    Return integer costs and marginals with common denominator len(bases),
    plus the selected pairs. All costs here are sums over the samples.
    """
    N = len(bases)
    assert N and len(seqs) == N
    bit_count = [0]*n
    win = [[0]*n for _ in range(n)]
    pair_error = [[0]*n for _ in range(n)]
    for seq, B in zip(seqs, bases):
        bits = [(B >> i) & 1 for i in range(n)]
        for t, i in enumerate(seq):
            bit_count[i] += bits[i]
            for j in seq[t+1:]:
                win[i][j] += 1
                pair_error[min(i,j)][max(i,j)] += 1-bits[i]+bits[j]

    @lru_cache(None)
    def dp(z):
        if not z:
            return 0, ()
        i = (z & -z).bit_length()-1
        V = z ^ (1 << i)
        cost, pairs = dp(V)
        cost += min(bit_count[i], N-bit_count[i])
        for j in items(V):
            if pair_error[i][j] >= min(bit_count[i], N-bit_count[i]) + min(bit_count[j], N-bit_count[j]):
                continue
            v, rest = dp(V ^ (1 << j))
            if pair_error[i][j]+v < cost:
                cost = pair_error[i][j]+v
                pairs = ((i,j),)+rest
        return cost, pairs

    cost, pairs = dp((1 << n)-1)
    q = [int(2*c > N)*N for c in bit_count]
    for i,j in pairs:
        q[i],q[j] = win[i][j],win[j][i]
        assert q[i]+q[j] == N
    dp.cache_clear()
    return cost, pairs, tuple(q)


def round_rules(n, N, rules):
    """Two-color the paths and even cycles. Compare integer marginals."""
    neighbors = [[] for _ in range(n)]
    for _, pairs, _ in rules:
        for i,j in pairs:
            neighbors[i].append(j)
            neighbors[j].append(i)
    color = [None]*n
    for i in range(n):
        if color[i] is not None:
            continue
        color[i] = 0
        stack = [i]
        while stack:
            u = stack.pop()
            for v in neighbors[u]:
                if color[v] is None:
                    color[v] = 1-color[u]
                    stack.append(v)
                assert color[v] != color[u]
    # Endpoints are measured in units of 1/(4N).
    cuts = {N, 3*N}
    for _, _, q in rules:
        for p, c in zip(q, color):
            e = 4*(N-p if c else p)
            if N < e < 3*N:
                cuts.add(e)
    borders = sorted(cuts)
    best = None
    for x,y in zip(borders, borders[1:]):
        # Midpoint in units of 1/(8N).
        T = []
        for _, pairs, q in rules:
            z = mask_of(i for i in range(n)
                        if 8*q[i] > (8*N-x-y if color[i] else x+y))
            for i,j in pairs:
                assert ((z>>i) ^ (z>>j)) & 1
            assert all(4*q[i] >= N for i in items(z))
            T.append(z)
        candidate = ((T[0]^T[1]).bit_count(), T)
        if best is None or candidate < best:
            best = candidate
    mismatch = sum(abs(p-q) for p,q in zip(rules[0][2],rules[1][2]))
    assert N*best[0] <= 2*mismatch
    return best[1]


def _trial(n, r, greedy, rng, h, steps, samples, prepare):
    p = [0.0]*n
    w = [rng.random() for _ in range(n)]
    for i in range(h.bit_length()):
        delta = 1.0/(1<<i)
        p = yield from _stage(greedy, r, rng, w, p, h, delta, steps, samples, prepare)
        greedy.stats['stages'] += 1
    costs = _sides(w, p)
    seqs = [[order(costs[s], [noise(rng) for _ in range(n)], 1.0/h)
             for _ in range(samples)] for s in (0,1)]
    draws = yield from parallel(greedy.many(s, seqs[s], r, [None]*samples) for s in (0,1))
    rules = [fit(n, seqs[s], draws[s]) for s in (0,1)]
    for err, pairs, q in rules:
        greedy.stats['empirical_errors'] += err
        greedy.stats['pairs'] += len(pairs)
    T = round_rules(n, samples, rules)
    B = yield from parallel(greedy.get(s, tuple(items(T[s])), r) for s in (0,1))
    greedy.stats['rank_loss'] += sum(t.bit_count()-b.bit_count() for t,b in zip(T,B))
    greedy.stats['trials'] += 1
    return B[0] & B[1]


def _plan(n, rng, stats, rank_mode, h, steps, samples, trials, prepare, audit):
    if not n:
        return 0
    greedy = Greedy(n, rank_mode, stats, rng.getrandbits(64), audit)
    full_bases = yield from parallel(greedy.get(s, tuple(range(n)), n) for s in (0,1))
    max_r = min(B.bit_count() for B in full_bases)
    runs = [_trial(n, r, greedy, random.Random(rng.getrandbits(64)), h,
                   steps, samples, prepare)
            for r in range(1,max_r+1) for _ in range(trials)]
    candidates = yield from parallel(runs)
    checks = yield [(s, X) for X in candidates for s in (0,1)]
    start = 0
    for j,X in enumerate(candidates):
        ok = checks[2*j:2*j+2]
        if rank_mode:
            ok = [r == X.bit_count() for r in ok]
        if all(ok) and X.bit_count() > start.bit_count():
            start = X
    stats['rounded_size'] = start.bit_count()
    return (yield from _as_independence(finish_plan(n, start, stats), rank_mode))


def _solve(n, f, g, rank_mode, seed=779, samples=16, h=None, steps=None,
           trials=1, prepare=None, audit=None):
    if n < 0 or trials < 1 or samples < 1:
        raise ValueError('Use n >= 0 and at least one sample and trial.')
    if h is None:
        h = 1
        while (h*h < n if rank_mode else h**11 < n**4):
            h *= 2
    if steps is None:
        steps = 3*h
    if h < 1 or (h & (h-1)) or steps < 1:
        raise ValueError('Use a positive power of two for h and positive steps.')
    if prepare is None:
        prepare = not rank_mode
    stats = Counter()
    plan = _plan(n, random.Random(seed), stats, rank_mode, h, steps, samples,
                 trials, prepare, audit)
    return _driver(plan, (f,g), stats), stats


def solve(n, independent_one, independent_two, **options):
    """Small-instance solver. Both input functions return Booleans on masks."""
    return _solve(n, independent_one, independent_two, False, **options)


def solve_rank(n, rank_one, rank_two, **options):
    """Small-instance solver. Both input functions return ranks of masks."""
    return _solve(n, rank_one, rank_two, True, **options)


if __name__ == '__main__':
    edges = [(0,0), (0,1), (1,0), (2,1), (2,2), (3,2), (3,3)]
    def rank(s):
        return lambda z: len({edges[i][s] for i in items(z)})
    def indep(s):
        f = rank(s)
        return lambda z: f(z) == z.bit_count()
    for algorithm, oracle in ((solve_rank, rank), (solve, indep)):
        answer, info = algorithm(len(edges), oracle(0), oracle(1),
                                 h=2, samples=8, steps=4)
        print(algorithm.__name__, 'matching of size', answer.bit_count(),
              [edges[i] for i in items(answer)])
        print(dict(info))

