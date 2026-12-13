"""Deterministic cardinality matroid intersection using two subset-rank oracles.

A subset of {0,...,n-1} is represented by a nonnegative Python int bit mask.
Only calls through Solver.q count toward the algorithm's rank-query total.
Optional checks and reference computations are separate from that total.
"""
from dataclasses import dataclass
from typing import Callable

Rank = Callable[[int], int]


def bits(x):
    while x:
        v = x & -x
        yield v
        x ^= v


def split(x):
    """Split a non-singleton mask into two almost equally large masks."""
    left, right = 0, x
    for _ in range(x.bit_count() // 2):
        b = right & -right
        left |= b
        right ^= b
    return left, right


def locate(x, hit):
    """Return a singleton in x given an OR predicate known to hold on x."""
    assert x
    while x & (x - 1):
        a, b = split(x)
        x = a if hit(a) else b
    return x


def report(x, hit):
    """Report every marked singleton by recursive group tests."""
    if not x or not hit(x):
        return 0
    if not x & (x - 1):
        return x
    a, b = split(x)
    return report(a, hit) | report(b, hit)


class RankTree:
    """Maintain the positive singletons of a decreasing sequence of quotients."""
    __slots__ = ("x", "old", "support", "children")

    def __init__(self, x):
        assert x
        self.x = x
        self.old = None
        self.support = 0
        self.children = None

    def refresh(self, rank):
        # A zero rank stays zero. No further queries to this node are needed.
        if self.old == 0:
            return 0
        v = rank(self.x)
        assert 0 <= v <= self.x.bit_count()
        if self.old == v:
            return self.support
        assert self.old is None or self.old > v
        self.old = v
        if v == 0:
            self.support = 0
        elif not self.x & (self.x - 1):
            self.support = self.x
        else:
            if self.children is None:
                self.children = tuple(RankTree(y) for y in split(self.x))
            a, b = self.children
            self.support = a.refresh(rank) | b.refresh(rank)
        return self.support


@dataclass
class Result:
    common: int
    first_side: int   # X with rank1(X) + rank2(E minus X) = |common|
    queries: dict
    phases: list      # (shortest distance, number of augmentations)

    @property
    def total_queries(self):
        return sum(self.queries.values())


class Solver:
    def __init__(self, n: int, rank1: Rank, rank2: Rank):
        self.n = n
        self.E = (1 << n) - 1
        self.rank = (None, rank1, rank2)
        self.counts = dict(layers=0, trees=0, ends=0, paths=0)
        self.phases = []

    def q(self, i, x, kind):
        assert x & ~self.E == 0
        self.counts[kind] += 1
        return self.rank[i](x)

    def layers(self, s, lower):
        """Find exact layers up to the first reachable sink, or a dual witness."""
        seen = 0
        eligible = 0
        L = [0]
        threshold = 1
        k = s.bit_count()
        while True:
            # lower[j] is the set of vertices previously given label j.
            if threshold < len(lower):
                eligible |= lower[threshold]
            if threshold % 2:
                pool = eligible & ~seen & ~s
                base = s & ~seen
                base_size = base.bit_count()
                block = report(pool, lambda y: self.q(1, base | y, 'layers') > base_size)
            else:
                whole = s | seen
                if self.q(2, whole, 'layers') > k:
                    return L, None
                pool = eligible & ~seen & s
                block = report(pool, lambda y: self.q(2, whole & ~y, 'layers') > k - y.bit_count())
            if not block:
                return L, self.E & ~seen
            L.append(block)
            seen |= block
            threshold += 1

    def block(self, s, L):
        """Exhaust the current shortest length with local exchanges."""
        k = s.bit_count()
        d = len(L)
        assert d >= 2 and d % 2 == 0
        P = [0] * d
        trees = [None] + [RankTree(x) for x in L[1:]]
        width = 0
        while True:
            R = [0] * d
            for j in range(1, d):
                if j % 2:
                    # The formula also handles j=1 with dummy predecessor 0.
                    T = (s & ~P[j-1] & ~R[j-1]) | P[j]
                    u = T.bit_count()
                    R[j] = trees[j].refresh(lambda y: self.q(1, T | y, 'trees') - u)
                else:
                    T = (s & ~P[j]) | P[j-1] | R[j-1]
                    R[j] = trees[j].refresh(
                        lambda y: (y & ~P[j]).bit_count() + self.q(2, T & ~y, 'trees') - k)
                assert not R[j] & P[j]
                if not R[j]:
                    break
            if not R[-1]:
                break
            end = s | P[-1]
            if self.q(2, end | R[-1], 'ends') == k + width:
                break
            # Reconstruct only a successful path. All predicates are ORs.
            path = [0] * d
            path[-1] = locate(R[-1], lambda y: self.q(2, end | y, 'paths') > k + width)
            for j in range(d - 1, 1, -1):
                if j % 2:
                    C = (s & ~P[j-1]) | P[j] | path[j]
                    path[j-1] = locate(R[j-1], lambda x:
                        self.q(1, C & ~x, 'paths') > k - x.bit_count())
                else:
                    C = (s & ~P[j] & ~path[j]) | P[j-1]
                    path[j-1] = locate(R[j-1], lambda x:
                        self.q(2, C | x, 'paths') > k - 1)
            for j in range(1, d):
                P[j] |= path[j]
            width += 1
        assert width
        out = s
        for y in P:
            out ^= y
        assert out.bit_count() == k + width
        self.phases.append((d, width))
        return out

    def solve(self, initial=0):
        """'initial' may be any promised common independent set."""
        s = initial
        lower = [0, self.E]
        while True:
            L, witness = self.layers(s, lower)
            if witness is not None:
                return Result(s, witness, self.counts.copy(), self.phases.copy())
            # Keep the old labels, clipping all larger distances at d.
            tail = self.E
            for layer in L:
                tail &= ~layer
            lower = L + [tail]
            s = self.block(s, L)


def intersect(n, rank1, rank2, initial=0):
    return Solver(n, rank1, rank2).solve(initial)


def best_orientation(n, rank1, rank2):
    """Pick the primal or dual orientation using only the two full ranks.

    If dualized, phases describe the solved dual instance. The common set and
    first_side are always in the original instance. All oracle calls are counted.
    """
    if not n:
        return intersect(0, rank1, rank2)
    E = (1 << n) - 1
    a, b = rank1(E), rank2(E)
    if a + b <= n:
        out = intersect(n, rank1, rank2)
        out.queries['orientation'] = 2
        return out

    def dual1(x):
        return x.bit_count() - a + rank1(E ^ x)

    def dual2(x):
        return x.bit_count() - b + rank2(E ^ x)

    out = intersect(n, dual1, dual2)
    out.queries['orientation'] = 2
    out.queries['extensions'] = 0

    def extend(f, r):
        A = out.common
        for e in bits(E ^ A):
            if A.bit_count() == r:
                break
            out.queries['extensions'] += 1
            if f(A | e) > A.bit_count():
                A |= e
        return A

    first = extend(dual1, n-a)
    second = extend(dual2, n-b)
    assert first & second == out.common
    out.common = E ^ (first | second)
    out.first_side ^= E
    return out

