"""Las Vegas exact intersection below n sqrt(r) in expected rank queries.

Example: out = below(n, rank1, rank2).  Input and output use the same
integer subset masks as rankmi.py. Shared price routines support Section 5.
The default randomness is independent of the input.  A seeded generator
can also be supplied to reproduce tests.  All witness checks used by the
algorithm go through counted rank calls.  Test observers are optional.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import isqrt
from random import SystemRandom

from rankmi import Solver, RankTree, Result, bits, report


def floor_root(n, k):
    """Integer part of n**(1/k), for nonnegative n and positive k."""
    assert n >= 0 and k >= 1
    lo, hi = 0, 1 << ((n.bit_length()+k-1)//k)
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return lo


@lru_cache(maxsize=16)
def detector(q):
    """Return the rows and blocks of a subset-count detecting matrix.

    A row is an integer mask in local coordinates [0,q). A block is
    (S,offset,number of used slots), with pairs listed in decoding order.
    """
    assert q > 0
    length = 1
    while length * (1 << (length-1)) < q:
        length += 1
    N = 1 << length
    rows = [0]*N
    blocks = []
    off = 0
    for S in sorted(range(1, N), key=int.bit_count, reverse=True):
        size = min(q-off, S.bit_count())
        blocks.append((S, off, size))
        # Index the even subsets of S in a fixed order.
        even = {}
        sub = S
        while True:
            if sub.bit_count() % 2 == 0:
                even[sub] = len(even)
            if not sub:
                break
            sub = (sub-1) & S
        for t in range(N):
            index = even.get(t & S)
            if index is None:
                continue
            first = index.bit_length()  # slot a contributes iff index < 2**a
            if first < size:
                rows[t] |= ((1 << size) - (1 << first)) << off
        off += size
        if off == q:
            break
    assert off == q
    return tuple(rows), tuple(blocks)


def decode(q, counts):
    """Return a possible mask for the counts or None on a detected error.

    Correct on all vectors of subset counts. For arbitrary answers the
    caller must check independence of this mask and rank zero of its complement.
    """
    rows, blocks = detector(q)
    assert len(counts) == len(rows)
    residual = list(counts)
    x = 0
    for S, off, size in blocks:
        sub, value = S, 0
        while True:
            value += (-1 if sub.bit_count() % 2 else 1) * residual[sub]
            if not sub:
                break
            sub = (sub-1) & S
        if not (0 <= value < 1 << size):
            return None
        local = value << off
        x |= local
        if local:
            for t, row in enumerate(rows):
                residual[t] -= (row & local).bit_count()
    return None if any(residual) else x


def scatter(local, items):
    return sum(items[v.bit_length()-1] for v in bits(local))


def singletons(V, rank):
    return sum(v for v in bits(V) if rank(v))


def coin_group(items, rank, stats=None):
    """Return all nonloops of a group. Count data need not be modular."""
    q = len(items)
    if not q:
        return 0
    V = sum(items)
    rows, _ = detector(q)
    if stats is not None:
        stats["groups"] = stats.get("groups", 0)+1
    answers = [rank(scatter(row, items)) for row in rows]
    local = decode(q, answers)
    if local is not None:
        P = scatter(local, items)
        if rank(P) == P.bit_count() and rank(V ^ P) == 0:
            return P
    if stats is not None:
        stats["fallback"] = stats.get("fallback", 0)+1
    return singletons(V, rank)


def thin(V, W, h, b, trials, rng, stats=None):
    """Report candidates in W hidden by the sample, leaving a dense remainder.

    h is a pair of ranks indexed by 0 and 1. W must have rank <= 2*b in
    each. V is the complete input of the partial report, before contraction.
    """
    m = V.bit_count()
    wits = [0, 0]
    while W:
        size = W.bit_count()
        if size*b < m or size < b**3:
            for i in (0, 1):
                wits[i] |= singletons(W, h[i])
                W &= ~wits[i]
            break
        old = [f(W) for f in h]
        assert max(old) <= 2*b
        remaining = list(bits(W))
        for _ in range(trials):
            Y = sum(rng.sample(remaining, b**3))
            for i, f in enumerate(h):
                rY = f(Y)
                if rY < old[i]:
                    hits = report(W & ~Y, lambda x: f(Y | x) > rY)
                    assert hits
                    wits[i] |= hits
                    W ^= hits
                    if stats is not None:
                        stats["drops"] = stats.get("drops", 0)+1
                    break
            else:
                continue
            break
        else:
            break
    return tuple(wits)


def partial(V, h, b, rng, trials=320, group_size=None, stats=None):
    """Return two disjoint masks of reported elements, one per witness.

    The stated estimates apply with |V| >= b**7, b sufficiently large and
    the default trials and group size. The function accepts smaller inputs
    for the test suite. The reported witnesses remain exact for all sizes.
    """
    assert b >= 2 and trials > 0
    items = list(bits(V))
    if len(items) < 2*b:
        first = singletons(V, h[0])
        return first, singletons(V & ~first, h[1])
    if stats is not None:
        stats["partial"] = stats.get("partial", 0)+1
    rng.shuffle(items)
    s = rng.randrange(b, 2*b)
    X = sum(items[:s])
    group_size = group_size or floor_root(b, 3)
    assert group_size > 0
    wits = [0, 0]
    W = V
    for i, f in enumerate(h):
        r = f(X)
        for start in range(s, len(items), group_size):
            G = items[start:start+group_size]
            if len(G) != group_size:
                P = singletons(sum(G), lambda x: f(X | x)-r)
            else:
                P = coin_group(G, lambda x: f(X | x)-r, stats)
            wits[i] |= P & W
            W &= ~P
    if stats is not None:
        stats["hidden"] = stats.get("hidden", 0) + W.bit_count()
    u, v = thin(V, W, h, b, trials, rng, stats)
    return wits[0] | u, wits[1] | v



@dataclass(frozen=True)
class Parameters:
    threshold: int
    D: int
    b: int
    L: int
    m0: int
    trials: int = 320
    group_size: int | None = None


def parameters(n, R):
    """Use integer arithmetic and round logarithms up to constant factors."""
    assert n >= 1 and 2 <= R <= 2*n
    ell = (R-1).bit_length()
    z2 = ell * (1+ell).bit_length()
    a = 1 + isqrt((R-1)//z2)
    D = 1 + isqrt(R*z2-1)
    b = 1 + floor_root(R-1, 40)
    # Ceiling of n/R**(3/5), guarded so partial reports have enough elements.
    m0 = 1 + floor_root((n**5-1)//(R**3), 5)
    return Parameters(a, D, b, b, max(m0, b**7))


class BelowSolver(Solver):
    def __init__(self, n, f, g, rng=None, observer=None):
        super().__init__(n, f, g)
        self.counts.update(greedy=0, extend=0, checkpoint=0, direct=0, partial=0, swap=0)
        self.stats = dict(sweeps=0, visits=0, promotions=0, swaps=0, gains=0)
        self.rng = SystemRandom() if rng is None else rng
        self.observer = observer
        self.full2 = None

    def greedy(self):
        S = 0
        for v in bits(self.E):
            if (self.q(1, S | v, "greedy") > S.bit_count() and
                    self.q(2, S | v, "greedy") > S.bit_count()):
                S |= v
        return S

    def extend(self, S, which):
        for v in bits(self.E ^ S):
            if self.q(which, S | v, "extend") > S.bit_count():
                S |= v
        return S

    def sigma(self, i, Y, kind):
        if i == 0:
            return self.q(1, Y, kind)
        assert i == 1 and self.full2 is not None
        return Y.bit_count()-self.full2+self.q(2, self.E ^ Y, kind)

    def cheapest(self, i, B, v, price):
        """Find a minimum-price eligible tail. There is one by the witness."""
        items = sorted(bits(B), key=price.__getitem__)
        assert items and not B & v
        lo, hi = 0, len(items)
        while lo+1 < hi:
            mid = (lo+hi)//2
            T = B ^ sum(items[:mid])
            if self.sigma(i, T | v, "swap") > T.bit_count():
                hi = mid
            else:
                lo = mid
        return items[hi-1]

    def noncheckpoint(self, V, h, B, settings, j):
        """Obtain witnesses at one level without a checkpoint."""
        if V.bit_count() < settings.m0:
            first = singletons(V, h[0])
            return first, singletons(V & ~first, h[1])
        return partial(V, h, settings.b, self.rng, settings.trials,
                       settings.group_size, self.stats)

    def sweeps(self, S, settings, custom_report=None):
        """Run the price stage from a common set, returning a common set.

        custom_report(V,h,j) is used only by tests at noncheckpoint levels.
        It may omit any elements, but returned witnesses must be valid.
        The optional observer sees immutable snapshots after each transition.
        """
        a, D, b, L, m0 = (settings.threshold, settings.D, settings.b,
                           settings.L, settings.m0)
        assert D > 0 and b >= 2 and L >= 1 and m0 >= 0
        base2 = self.extend(S, 2)
        self.full2 = base2.bit_count()
        B = [self.extend(S, 1), self.E ^ base2]
        checkpoints = {}
        price = {x: 0 for x in bits(self.E)}
        classes = [self.E]+[0]*D

        def notify(name, *args):
            if self.observer is not None:
                self.observer(name, tuple(B), tuple(classes), *args)

        notify("start")
        while True:
            self.stats["sweeps"] += 1
            recorded = [0, 0]
            duplicates = B[0] & B[1]
            high = self.E
            for j in range(D):
                V = classes[j] & ~duplicates
                m = V.bit_count()
                self.stats["visits"] += m
                if not V or j == 0:
                    wits = (0, 0)
                else:
                    checkpoint = j % L == 0
                    kind = ("checkpoint" if checkpoint else
                            "direct" if m < m0 else "partial")

                    def oracle(i):
                        T = B[i] & high
                        rT = T.bit_count()
                        return lambda y: self.sigma(i, T | y, kind)-rT

                    h = (oracle(0), oracle(1))
                    if checkpoint:
                        if j not in checkpoints:
                            checkpoints[j] = (RankTree(self.E), RankTree(self.E))
                        first = checkpoints[j][0].refresh(h[0]) & V
                        second = checkpoints[j][1].refresh(h[1]) & V & ~first
                        wits = first, second
                    elif custom_report is not None:
                        wits = custom_report(V, h, j)
                    else:
                        wits = self.noncheckpoint(V, h, B, settings, j)
                u, v = wits
                assert not (u & v or (u | v) & ~V)
                recorded[0] |= u
                recorded[1] |= v
                Z = V & ~(u | v)
                self.stats["promotions"] += Z.bit_count()
                for x in bits(Z):
                    price[x] = j+1
                classes[j] ^= Z
                classes[j+1] |= Z
                high &= ~classes[j]
                if V:
                    notify("promote", j, V, u, v)

            holes = self.E & ~(B[0] | B[1])
            available = holes & ~classes[D]
            if not available:
                notify("stop")
                return B[0] & ~B[1]
            x = available & -available
            while True:
                assert x & (recorded[0] | recorded[1])
                i = 0 if x & recorded[0] else 1
                y = self.cheapest(i, B[i], x, price)
                assert price[y] < price[x]
                B[i] ^= x | y
                self.stats["swaps"] += 1
                notify("swap", i, x, y)
                if y & B[1-i]:
                    break
                x = y
            self.stats["gains"] += 1
            assert (self.E & ~(B[0] | B[1])).bit_count()+1 == holes.bit_count()
            notify("gain")

    def solve_below(self, settings=None):
        """Run the complete algorithm. Parameters may be overridden for tests."""
        s = self.greedy()
        R = 2*s.bit_count()
        if not R:
            return self.solve(s)
        settings = settings or parameters(self.n, R)
        lower = [0, self.E]
        while True:
            L, witness = self.layers(s, lower)
            if witness is not None:
                return Result(s, witness, self.counts.copy(), self.phases.copy())
            if len(L) >= settings.threshold:
                break
            lower = L + [self.E ^ sum(L)]
            s = self.block(s, L)
        s = self.sweeps(s, settings)
        return self.solve(s)


def below(n, rank1, rank2, rng=None):
    """Return a maximum common set, a rank-sum certificate, and query counts."""
    return BelowSolver(n, rank1, rank2, rng).solve_below()

