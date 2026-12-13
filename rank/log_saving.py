"""Exact intersection using a sequence of truncated price stages.

This implements the randomized rank algorithm in Section 5. Integers are
subset masks. Each original rank call is included in out.total_queries.
"""
from dataclasses import replace
from functools import lru_cache
from math import isqrt

from below import BelowSolver, floor_root, parameters, singletons, scatter
from rankmi import bits, report, Result


def record(stats, event, amount=1):
    if stats is not None:
        stats[event] = stats.get(event, 0)+amount


class Inconsistent(Exception):
    """The attempted count transcript is not consistent with the decoder."""


@lru_cache(maxsize=16)
def int_matrix(n, w):
    """A detecting matrix for n unsigned w-bit integers."""
    assert n > 0 and w > 0
    length = 1
    while length * (1 << (length-1)) < n*w:
        length += 1
    dimension = 1 << length
    rows = [0]*dimension
    blocks = []
    off = 0
    for S in sorted(range(1, dimension), key=int.bit_count, reverse=True):
        count = min(n-off, (S.bit_count()+w-1)//w)
        blocks.append((S, off, count))
        index = {}
        sub = S
        while True:
            if not sub.bit_count() % 2:
                index[sub] = len(index)
            if not sub:
                break
            sub = (sub-1) & S
        for t in range(dimension):
            i = index.get(t & S)
            if i is None:
                continue
            first = (i.bit_length()+w-1)//w
            if first < count:
                rows[t] |= ((1 << count)-(1 << first)) << off
        off += count
        if off == n:
            break
    assert off == n
    return tuple(rows), tuple(blocks)


def count_vector(parts, w, query, force=False):
    """Recover counts on disjoint parts, each promised to fit in w bits."""
    n = len(parts)
    if not n:
        return []
    length = 1
    while length*(1 << (length-1)) < n*w:
        length += 1
    if (1 << length) >= n and not force:
        return [query(A) for A in parts]
    rows, blocks = int_matrix(n, w)
    residual = [query(scatter(row, parts)) for row in rows]
    values = [0]*n
    for S, off, count in blocks:
        value = 0
        sub = S
        while True:
            value += (-1 if sub.bit_count() % 2 else 1)*residual[sub]
            if sub == 0:
                break
            sub = (sub-1) & S
        if not (0 <= value < 1 << (w*count)):
            raise Inconsistent
        for j in range(count):
            values[off+j] = (value >> (w*j)) & ((1 << w)-1)
        mask = ((1 << count)-1) << off
        for t, row in enumerate(rows):
            residual[t] -= scatter(row & mask, values)
    if any(residual):
        raise Inconsistent
    return values


def sparse_decode(items, query, stats=None):
    """Given exact subset counts on 'items', recover the marked mask."""
    q = len(items)
    V = sum(items)
    t = query(V)
    if t < 0 or t > q:
        raise Inconsistent
    flip = t > q//2
    s = q-t if flip else t
    record(stats, "sparse zeros" if flip else "sparse ones")
    record(stats, "minority bits", s)

    def marks(X):
        return X.bit_count()-query(X) if flip else query(X)

    if not s:
        return V if flip else 0
    if s*s <= q:
        Y = report(V, lambda A: marks(A) > 0)
        if Y.bit_count() != s:
            raise Inconsistent
        return V ^ Y if flip else Y

    stride = (q+s-1)//s
    blocks = [sum(items[i:i+stride]) for i in range(0, q, stride)]
    counts = count_vector(blocks, stride.bit_length(), marks)
    if sum(counts) != s:
        raise Inconsistent
    waiting = list(zip(blocks, counts))
    Y = 0
    while waiting:
        groups = {}
        for G, z in waiting:
            if z < 0 or z > G.bit_count():
                raise Inconsistent
            if z == G.bit_count():
                Y |= G
            elif z:
                els = list(bits(G))
                left = sum(els[:len(els)//2])
                groups.setdefault(z.bit_length(), []).append((left, G ^ left, z))
        waiting = []
        for width, triples in groups.items():
            vals = count_vector([a for a, b, c in triples], width, marks)
            for (A, B, z), a in zip(triples, vals):
                waiting.append((A, a))
                waiting.append((B, z-a))
    return V ^ Y if flip else Y


def checked_group(items, f, stats=None):
    """Run the sparse decoder with verification and a linear fallback."""
    V = sum(items)
    q = len(items)
    record(stats, 'groups')
    calls = 0

    def ask(A):
        nonlocal calls
        calls += 1
        if calls > 32*q:
            raise Inconsistent
        return f(A)

    try:
        P = sparse_decode(items, ask, stats)
        if f(P) == P.bit_count() and f(V ^ P) == 0:
            return P
    except Inconsistent:
        pass
    record(stats, 'fallbacks')
    return singletons(V, f)


def sparse_partial(V, h, b, rng, trials=320, group_size=None, stats=None):
    """True nonloops in one rank with the residual flat guarantee in the note."""
    assert b >= 2 and trials > 0
    m = V.bit_count()
    if m < 2*b:
        return singletons(V, h)
    items = list(bits(V))
    rng.shuffle(items)
    s = rng.randrange(b, 2*b)
    X = sum(items[:s])
    r = h(X)
    q = group_size or floor_root(b, 3)
    assert q >= 1
    P = 0
    for first in range(s, m, q):
        G = items[first:first+q]
        if len(G) < q:
            P |= singletons(sum(G), lambda y: h(X | y)-r)
        else:
            P |= checked_group(G, lambda y: h(X | y)-r, stats)
    W = V ^ P
    record(stats, "hidden", W.bit_count())
    while W:
        size = W.bit_count()
        if size*b < m or size < b**3:
            P |= singletons(W, h)
            break
        rank = h(W)
        assert rank < 2*b
        if not rank:
            break
        pool = list(bits(W))
        for _ in range(trials):
            Y = sum(rng.sample(pool, b**3))
            rY = h(Y)
            if rY < rank:
                hits = report(W & ~Y, lambda Z: h(Y | Z) > rY)
                assert hits
                P |= hits
                W ^= hits
                record(stats, "thinning drops")
                break
        else:
            break
    return P


class PriceStage(BelowSolver):
    def noncheckpoint(self, V, h, B, settings, j):
        holes = V & ~(B[0] | B[1])
        record(self.stats, "hole visits", holes.bit_count())
        x = singletons(holes, h[0])
        witnesses = [x, singletons(holes ^ x, h[1])]
        for i in (0, 1):
            G = V & B[1-i]
            if not G:
                continue
            assert not G & B[i]
            if G.bit_count() < settings.m0:
                P = singletons(G, h[i])
            else:
                P = sparse_partial(G, h[i], settings.b, self.rng, settings.trials,
                                   settings.group_size, self.stats)
                record(self.stats, "partial calls")
                record(self.stats, "partial moves", (G ^ P).bit_count())
                record(self.stats, "partial stays", P.bit_count())
            witnesses[i] |= P
        return tuple(witnesses)


class LogSolver(BelowSolver):
    """Full algorithm. Optional overrides are for test cases."""
    price_solver = PriceStage

    def stage(self, S, R, settings, budget=None, observer=None):
        D = settings.D
        K = (8*R+D-1)//D if budget is None else budget
        assert K >= 0
        cap = S.bit_count()+K
        f, g = self.rank[1:]
        solver = self.price_solver(self.n, lambda x: min(cap, f(x)),
                                   lambda x: min(cap, g(x)), self.rng, observer)
        solver.allowance = K
        result = solver.sweeps(S, settings)
        assert S.bit_count() <= result.bit_count() <= cap
        assert solver.stats['sweeps'] <= K+1
        assert solver.stats['visits'] <= self.n*(D+K+1)
        assert solver.stats.get('hole visits', 0) <= K*(D+K+1)
        for name, v in solver.counts.items():
            self.counts[name] += v
        self.stages.append((D, K, S.bit_count(), result.bit_count(), solver.stats.copy()))
        return result

    def __init__(self, n, rank1, rank2, rng=None):
        super().__init__(n, rank1, rank2, rng)
        self.stages = []

    def solve_log(self, schedule=None, warm_threshold=None):
        S = self.greedy()
        R = 2*S.bit_count()
        if not R or (R < 8 and schedule is None):
            return self.solve(S)
        ell = (R-1).bit_length()
        d0 = 1+isqrt((R-1)//ell**6)
        end = (1+isqrt(R-1))*ell**3
        threshold = d0 if warm_threshold is None else warm_threshold
        lower = [0, self.E]
        while True:
            L, witness = self.layers(S, lower)
            if witness is not None:
                return Result(S, witness, self.counts.copy(), self.phases.copy())
            if len(L) >= threshold:
                break
            lower = L+[self.E ^ sum(L)]
            S = self.block(S, L)

        if schedule is None:
            base = parameters(self.n, R)
            D = d0
            schedule = []
            while True:
                schedule.append(replace(base, D=D))
                if D >= end:
                    break
                D *= 2
        for settings in schedule:
            S = self.stage(S, R, settings)
            # If S attains either full rank, that side alone certifies it.
            for which in (1, 2):
                if self.q(which, self.E, "extend") == S.bit_count():
                    return Result(S, self.E if which == 1 else 0,
                                  self.counts.copy(), self.phases.copy())
            # At most one extra untruncated search per scale.
            _, witness = self.layers(S, [0, self.E])
            if witness is not None:
                return Result(S, witness, self.counts.copy(), self.phases.copy())
        return self.solve(S)


def log_saving(n, rank1, rank2, rng=None):
    """Maximum common independent set and certificate in the original matroids."""
    return LogSolver(n, rank1, rank2, rng).solve_log()

