"""Exact parallel matroid intersection, reference implementation.

The algorithm uses only batches of Boolean independence tests. Elements are
0,...,n-1 and a set is the integer mask whose i-th bit records element i.
Queries in one yielded list can all be issued simultaneously. These tests use
a verified basis routine with polynomial work. Its sample counts have been
reduced so that the examples can be run on small inputs.

These generators model oracle calls. Their Python execution is sequential.
The high-probability constants are large, so each basis phase first tries
smaller pilot samples and accepts them only upon certified progress.
"""
from collections import Counter
import random

from exchange import drive, finish, items, mask_of, parallel


def ceil_root(n, p):
    lo, hi = 0, max(1, n)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**p < n:
            lo = mid
        else:
            hi = mid
    return hi


def ceil_div(a, b):
    return (a + b - 1) // b


def greedy_small(i, C, T):
    B = 0
    for x in items(T):
        if (yield [(i, C | B | (1 << x))])[0]:
            B |= 1 << x
    return B


class Basis:
    """All sets below are in the minor obtained by contracting C.

    Each request has an independent C and a disjoint live set T. Random
    estimates can change the progress, but each contraction or deletion is
    separately justified by actual oracle replies.
    """
    def __init__(self, n, rng, stats):
        self.L = max(1, n.bit_length())
        self.rng, self.stats = rng, stats

    def prefix(self, i, C, seq):
        """Return the longest independent prefix and its length."""
        lo, hi = 0, len(seq)+1
        while hi - lo > 1:
            mid = (hi + lo)//2
            ok = (yield [(i, C | mask_of(seq[:mid]))])[0]
            if ok:
                lo = mid
            else:
                hi = mid
        return mask_of(seq[:lo]), lo

    def circuit(self, i, C, labels):
        """The first circuit if a half-size prefix is dependent."""
        seq = self.rng.sample(labels, len(labels)//2)
        P, k = yield from self.prefix(i, C, seq)
        if k == len(seq):
            return ()
        W = P | (1 << seq[k])
        blocks, answer = [seq[:k+1]], []
        while blocks:
            hits = yield [(i, C | (W & ~mask_of(block))) for block in blocks]
            smaller = []
            for b, hit in zip(blocks, hits):
                if not hit:
                    continue
                if len(b) == 1:
                    answer.append(b[0])
                else:
                    j = len(b)//2
                    smaller.extend([b[:j], b[j:]])
            blocks = smaller
        return answer

    def trial(self, i, C, labels, G, f):
        """One holdout set. No certificates depend on another trial."""
        u = len(labels)
        d = ceil_div(u, min(512, f)*self.L)
        D = mask_of(self.rng.sample(labels, d))
        cand = list(items(D & G))
        if not cand:
            return 0
        V = [x for x in labels if not (D >> x & 1)]
        prefixes = yield from parallel(self.prefix(i, C, self.rng.sample(V, len(V)))
                                       for _ in range(min(256, f)*u))
        anchors = sorted({P for P, _ in prefixes})
        tests = [(i, C | P | (1 << x)) for P in anchors for x in cand]
        ok = yield tests
        # P spans x in the current minor exactly when C + P + x fails.
        return mask_of(cand[j % len(cand)] for j, v in enumerate(ok) if not v)

    def group_deletion(self, i, C, labels, G, f):
        D = yield from parallel(self.trial(i, C, labels, G, f)
                                for _ in range(f*self.L**2))
        return max(D, key=int.bit_count)

    def phase(self, i, C, T, f):
        """Try one phase. Result (contract, delete) is always safe."""
        m = T.bit_count()
        U, records = T, []
        while 2*U.bit_count() >= m:
            labels = list(items(U))
            u = len(labels)
            samples = [mask_of(self.rng.sample(labels, u//2))
                       for _ in range(f*self.L)]
            ok = yield [(i, C | sample) for sample in samples]
            if any(ok):
                return samples[ok.index(True)], 0
            if len(records) >= 1 + 4*ceil_root(m, 3):
                return 0, 0
            J = f*u*self.L
            reports = yield from parallel(self.circuit(i, C, labels) for _ in range(J))
            hits = Counter(x for report in reports for x in report)
            G = mask_of(x for x, c in hits.items() if 32*u*c >= J)
            if not G:
                return 0, 0
            records.append((labels, G))
            U &= ~G
        self.stats['groups'] += len(records)
        deletions = yield from parallel(self.group_deletion(i, C, labels, G, f)
                                        for labels, G in records)
        # Groups are disjoint, so adding the masks is their union.
        return 0, sum(deletions)

    def pick(self, i, C, T):
        """Basis of T after contracting C. This is an arbitrary basis."""
        assert C & T == 0
        self.stats['basis_calls'] += 1
        if not T:
            return 0
        live, B = T, 0
        while live.bit_count() >= 12:
            if (yield [(i, C | B | live)])[0]:
                B |= live
                live = 0
                break
            # If a pilot succeeds, all witnesses and the size reduction
            # are checked. The final constants suffice for inverse-polynomial
            # failure. Tiny inputs can always take the sequential fallback.
            progressed = False
            for exponent in range(22):
                f = 1 << exponent
                if live.bit_count() <= 256 and f > 2:
                    break
                I, D = yield from self.phase(i, C | B, live, f)
                assert (I | D) & ~live == 0 and not (I and D)
                if (I | D).bit_count()*(2**14)*self.L < live.bit_count():
                    self.stats['retries'] += 1
                    continue
                self.stats['contractions' if I else 'deletions'] += 1
                B |= I
                live &= ~(I | D)
                progressed = True
                break
            if not progressed:
                self.stats['basis_fallbacks'] += 1
                break
        if live:
            B |= (yield from greedy_small(i, C | B, live))
        # Certify the whole call, including the contraction anchor.
        tests = [(i, C | B)] + [(i, C | B | (1 << x)) for x in items(T & ~B)]
        ok = yield tests
        if not ok[0] or any(ok[1:]):
            raise AssertionError('Basis correctness check failed')
        return B

    def low_rank(self, i, C, ordered, k):
        """Merge blocks in a residual matroid of rank at most k."""
        assert k >= 1
        if not ordered:
            return 0
        blocks = [mask_of(ordered[j:j+k]) for j in range(0, len(ordered), k)]
        nodes = yield from parallel(self.pick(i, C, T) for T in blocks)
        while len(nodes) > 1:
            assert all(B.bit_count() <= k for B in nodes)
            merged = [nodes[j] | nodes[j+1] for j in range(0, len(nodes)-1, 2)]
            last = nodes[-1:] if len(nodes) % 2 else []
            nodes = (yield from parallel(self.pick(i, C, T) for T in merged)) + last
        assert nodes[0].bit_count() <= k
        return nodes[0]

    def ordered(self, i, C, order, k):
        """Prescribed greedy order on a rank-bounded minor."""
        if len(order) < 2:
            return (yield from greedy_small(i, C, mask_of(order)))
        if k == 0:
            return 0
        j = len(order)//2
        L, R = order[:j], order[j:]
        P = yield from self.low_rank(i, C, L, k)
        first, second = yield from parallel([self.ordered(i, C, L, k),
                                              self.ordered(i, C | P, R, k-P.bit_count())])
        return first | second

    def almost_independent(self, i, C, F, order, B):
        """Ordered update with independent old members B and forced prefix F.

        B and F are each independent after contracting C. Their union may
        be dependent. The exceptions are the members of order outside B.
        """
        if not order:
            return 0
        if not F and len(order) == B.bit_count():
            return B
        if len(order) == 1:
            return (yield from greedy_small(i, C | F, mask_of(order)))
        j = len(order)//2
        L, R = order[:j], order[j:]
        left = mask_of(L)
        BL, BR = B & left, B & ~left
        F0 = yield from self.pick(i, C | BL, F)
        Y0 = yield from self.pick(i, C | BL | F0, left & ~B)
        first, second = yield from parallel([
            self.almost_independent(i, C | F0, F & ~F0, L, BL),
            self.almost_independent(i, C | BL, F0 | Y0, R, BR)])
        return first | second


def auction(n, H, k, rng, stats, audit=None):
    basis = Basis(n, rng, stats)
    E, p = (1 << n)-1, [0]*n
    A, B = yield from parallel(basis.ordered(i, 0, list(range(n)), n) for i in (0, 1))
    while True:
        if audit is not None:
            audit(A, B, tuple(p))
        D = [e for e in items(A & ~B) if p[e] < 2*H]
        if len(D) < k:
            return A & B
        X = mask_of(D[:k])
        for e in items(X):
            p[e] += 1
        fixed = A & ~X
        left = sorted(items(E & ~fixed), key=lambda e: p[e]//2)
        right = sorted(items(B | X), key=lambda e: -((p[e]+1)//2))
        extra, B = yield from parallel([
            basis.ordered(0, fixed, left, k),
            basis.almost_independent(1, 0, 0, right, B)])
        A = fixed | extra
        stats['updates'] += 1
        assert stats['updates']*k <= 2*n*H


def plan(n, rng, stats, H=None, k=None, audit=None, **opts):
    """Yield batches of (side, mask) and receive the answers in the same order."""
    if n == 0:
        return 0
    m = ceil_root(n, 4)
    H = m if H is None else H
    k = m**3 if k is None else k
    assert H >= 1 and k >= 1
    initial = yield from auction(n, H, k, rng, stats, audit)
    stats['after_auction'] = initial.bit_count()
    answer = yield from finish(n, initial, rng, stats, **opts)
    assert answer.bit_count()-initial.bit_count() <= k-1+initial.bit_count()//H
    return answer


def solve(n, independent_one, independent_two, seed=2026, **kwargs):
    """Return (optimal_mask, statistics) using only two independence oracles."""
    if n < 0:
        raise ValueError('n must be nonnegative')
    stats = Counter()
    algorithm = plan(n, random.Random(seed), stats, **kwargs)
    return drive(algorithm, (independent_one, independent_two), stats), stats


if __name__ == '__main__':
    edges = [(0, 0), (0, 1), (1, 0), (2, 1), (2, 2), (3, 2), (3, 3)]
    def matching_oracle(side):
        def indep(mask):
            labels = {edges[e][side] for e in items(mask)}
            return len(labels) == mask.bit_count()
        return indep

    solution, counts = solve(len(edges), matching_oracle(0), matching_oracle(1), k=2, H=3)
    print('Matching of size', solution.bit_count(), [edges[x] for x in items(solution)])
    print(dict(counts))
