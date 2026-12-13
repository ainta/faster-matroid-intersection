"""Finite checks for below.py. All validation queries are external."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic

from rankmi import bits, intersect
from test_rankmi import matroids, binary_rank, random_oracle
from below import (below, BelowSolver, Parameters, detector, decode, coin_group,
                   partial, singletons, floor_root, parameters, thin)

rng = Random(67290613)
tally = Counter()
start = monotonic()


def verify(n, f, g, out, optimum=None):
    E = (1 << n)-1
    X, S = out.first_side, out.common
    assert 0 <= X <= E and 0 <= S <= E
    k = S.bit_count()
    assert f(S) == g(S) == k == f(X)+g(E ^ X)
    if optimum is not None:
        assert k == optimum
    tally["certificates"] += 1
    return k


def counted(n, f, g, observer=None):
    calls = [0]
    def wrap(h):
        def rank(x):
            calls[0] += 1
            return h(x)
        return rank
    return BelowSolver(n, wrap(f), wrap(g), rng, observer), calls


def flats(n, f):
    E = (1 << n)-1
    return [x for x in range(E+1)
            if all(f(x | e) > f(x) for e in bits(E ^ x))]


class Audit:
    """Inspect every state. Recompute the full flats outside the algorithm."""
    def __init__(self, n, f, g, r, params, exact=False):
        self.E = E = (1 << n)-1
        self.r = r
        self.params = params
        self.exact = exact
        G = g(E)
        self.sigma = (f, lambda x: x.bit_count()-G+g(E ^ x))
        self.full = [h(E) for h in self.sigma]
        self.cache = [dict(), dict()]

    def flat(self, i, X):
        memo = self.cache[i]
        if X not in memo:
            f = self.sigma[i]
            r = f(X)
            memo[X] = X | sum(e for e in bits(self.E ^ X) if f(X | e) == r)
        return memo[X]

    def __call__(self, name, B, C, *args):
        E, D = self.E, self.params.D
        assert sum(C) == E == sum(set(C))
        assert len(C) == D+1 and sum(x.bit_count() for x in C) == E.bit_count()
        A = B[0] & B[1]
        H = E & ~(B[0] | B[1])
        assert A & ~C[0] == 0
        size = (B[0] & ~B[1]).bit_count()
        assert size <= self.r
        for i in range(2):
            assert self.sigma[i](B[i]) == B[i].bit_count() == self.full[i]
        high = [sum(C[j:]) for j in range(D+1)]
        F = [[self.flat(i, x & B[i]) for x in high] for i in range(2)]
        price = {e: j for j, block in enumerate(C) for e in bits(block)}
        if name == "start":
            assert C[0] == E
            self.size = size
            self.promoted = []
            self.visits = 0
            self.s0 = size
            self.seen = [0]*D
        else:
            assert not (A & ~self.A)
            for i in range(2):
                for j in range(D+1):
                    assert not self.F[i][j] & ~F[i][j]
            tally["monotone transitions"] += 1
        if name == "promote":
            j, V, u, v = args
            self.visits += V.bit_count()
            Z = V & ~(u | v)
            assert V == self.C[j] & ~A and B == self.B
            assert not (u & v or (u | v) & ~V)
            assert not (self.seen[j] & Z)
            self.seen[j] |= Z
            assert C[j] == self.C[j] ^ Z and C[j+1] == self.C[j+1] | Z
            assert not (u & F[0][j] or v & F[1][j])
            if self.exact or j % self.params.L == 0:
                assert not Z & ~(F[0][j] & F[1][j])
            ranks = []
            for i in (0, 1):
                T = B[i] & high[j]
                ranks.append(self.sigma[i](T | Z)-T.bit_count())
            self.promoted.append((j, V, Z, ranks))
            tally["witnesses"] += (u | v).bit_count()
        elif name == "swap":
            i, x, y = args
            assert C == self.C and not (x & (self.B[0] | self.B[1]))
            assert B[i] == self.B[i] ^ x ^ y and B[1-i] == self.B[1-i]
            assert price[x] > price[y]
            eligible = [e for e in bits(self.B[i])
                        if self.sigma[i](self.B[i] ^ e ^ x) == self.full[i]]
            assert y in eligible and price[y] == min(price[e] for e in eligible)
            for t in range(price[y]+1):
                assert F[i][t] == self.F[i][t]
            tally["swap witnesses"] += 1
        elif name == "gain":
            self.size += 1
            assert size == self.size
        elif name == "stop":
            assert size == self.size and not (H & ~C[D])
            assert self.visits <= E.bit_count()*(D+size-self.s0+1)
            errors = 0
            for i in range(2):
                charges = 0
                for j in range(1, D):
                    T = B[i] & high[j]
                    inc = self.sigma[i](T | high[j+1])-T.bit_count()
                    errors += inc
                    bound = 0
                    for level, V, Z, ranks in self.promoted:
                        if j != level:
                            continue
                        missed = Z & ~F[i][j]
                        if missed:
                            for e in bits(missed):
                                assert j < price[e] <= j+self.params.L
                            charges += missed.bit_count()
                            bound += ranks[i]
                            tally["charged reports"] += 1
                    assert inc <= bound
                assert charges <= E.bit_count()*self.params.L
            if self.exact:
                assert errors == 0
            assert (self.r-size)*D <= 2*self.r+errors
            tally["price inequalities"] += 1
        self.B, self.C, self.F, self.A = B, C, F, A


def detector_checks():
    for q in range(1, 13):
        rows, _ = detector(q)
        for x in range(1 << q):
            assert decode(q, [(x & a).bit_count() for a in rows]) == x
            tally["decoder vectors"] += 1
    for q in list(range(13, 220)) + [255, 256, 257, 500, 512, 1000, 1024, 2048]:
        x = rng.getrandbits(q)
        rows, _ = detector(q)
        assert decode(q, [(x & a).bit_count() for a in rows]) == x
        tally["decoder vectors"] += 1
    print(f"Decoder used {len(rows)} counts for {q} unknown bits.", flush=True)
    stats = {}
    for n in range(1, 6):
        for f in matroids(n):
            for V in range(1, 1 << n):
                assert coin_group(list(bits(V)), f, stats) == singletons(V, f)
                tally["verified groups"] += 1
    assert stats["fallback"] > 0
    print("Groups on every restriction through n=5", stats, flush=True)


def partial_checks():
    for b in (2, 3, 4, 5):
        for rep in range(30):
            # Low rank parallel classes, loops and rare singletons.
            n = max(b**4, 100)+rep
            E = (1 << n)-1
            def classes():
                groups = [0]*b
                for e in bits(E):
                    i = rng.randrange(b+1)
                    if i < b:
                        groups[i] |= e
                groups = [x & ~7 for x in groups]+[1, 2, 4]
                return [x for x in groups if x]
            A, B = classes(), classes()
            f = lambda x: sum(bool(x & a) for a in A)
            g = lambda x: sum(bool(x & a) for a in B)
            stats = {}
            u, v = partial(E, (f, g), b, rng, 20, 23, stats)
            assert u & v == 0 and not u & ~sum(A) and not v & ~sum(B)
            Z = E & ~(u | v)
            assert max(f(Z), g(Z)) <= 2*b
            # In a partition matroid with unit capacities, a smallest
            # nonempty complement of a flat on Z is one surviving class.
            for a in A+B:
                if a & Z:
                    assert (a & Z).bit_count()*b**5 >= n
            tally["thinning drops"] += stats.get("drops", 0)
            tally["low rank reports"] += 1
    assert tally["thinning drops"] > 0
    # Exercise a nontrivial density threshold, n/b**5=20.
    n, b = 640, 2
    E = (1 << n)-1
    groups = [1, 6, 0x7f8, E ^ 0x7ff]
    h = lambda x: sum(bool(x & m) for m in groups)
    for _ in range(32):
        u, v = thin(E, E, (h, h), b, 320, rng)
        Z = E & ~(u | v)
        assert not (Z & 0x7ff)
        assert all(not (Z & a) or (Z & a).bit_count() >= 20 for a in groups)
        tally["density tests"] += 1
    for q in [64, 128, 256, 512, 1024]:
        n = q*3+8
        E = (1 << n)-1
        P, Q = rng.getrandbits(n), rng.getrandbits(n)
        f, g = lambda x: (x & P).bit_count(), lambda x: (x & Q).bit_count()
        stats = {}
        u, v = partial(E, (f, g), 4, rng, 8, q, stats)
        assert not (u & v or u & ~P or v & ~Q)
        assert not stats.get("fallback")
        assert max(f(E ^ (u | v)), g(E ^ (u | v))) <= 8
        tally["large modular tests"] += 1
    print("Partial reports and thinning checked.", flush=True)



def omit_random(V, h, j):
    u = singletons(V, h[0]) & rng.getrandbits(V.bit_length())
    v = singletons(V & ~u, h[1]) & rng.getrandbits(V.bit_length())
    return u, v


def exercise(n, f, g, r, settings, exact=False, custom=None, initial=0):
    observer = Audit(n, f, g, r, settings, exact)
    solver, calls = counted(n, f, g, observer)
    current = solver.sweeps(initial, settings, custom)
    assert f(current) == g(current) == current.bit_count() >= initial.bit_count()
    assert solver.stats["sweeps"] == solver.stats["gains"]+1
    out = solver.solve(current)
    assert calls[0] == out.total_queries
    verify(n, f, g, out, r)
    tally["audited solves"] += 1


def exhaustive():
    for n, count in enumerate([1, 2, 5, 16, 68, 406]):
        functions = list(matroids(n))
        assert len(functions) == count
        for f in functions:
            for g in functions:
                r = max(x.bit_count() for x in range(1 << n)
                        if f(x) == g(x) == x.bit_count())
                solver, calls = counted(n, f, g)
                out = solver.solve_below()
                assert calls[0] == out.total_queries
                verify(n, f, g, out, r)
                tally["exhaustive default"] += 1
                if n <= 4:
                    exercise(n, f, g, r, Parameters(1, 6, 2, 1, 0), True)
                    exercise(n, f, g, r, Parameters(1, 7, 2, 3, 0), custom=omit_random)
                    exercise(n, f, g, r, Parameters(1, 5, 2, 3, 0, 3, 4))
                    exercise(n, f, g, r, Parameters(1, 5, 2, 8, 0),
                             custom=lambda V, h, j: (0, 0))
        print(f"n={n}, all {count**2} ordered pairs, through {monotonic()-start:.1f}s",
              flush=True)


def random_tests():
    for t in range(900):
        n = rng.randint(3, 29)
        f, g = random_oracle(n), random_oracle(n)
        if t % 9 == 0:
            n = 8
            order = list(bits(255))
            rng.shuffle(order)
            pairs = [order[j] | order[j+1] for j in (0, 2, 4, 6)]
            special = {pairs[a] | pairs[b] for a, b in combinations(range(4), 2)
                       if (a, b) != (2, 3)}
            f = lambda x: min(4, x.bit_count())-(x in special)
            g = random_oracle(n)
            tally["Vamos tests"] += 1
        f, g = lru_cache(None)(f), lru_cache(None)(g)
        r = intersect(n, f, g).common.bit_count()
        params = Parameters(1, rng.randint(3, 12), 2, rng.randint(1, 5), 0, 3, 7)
        init = 0
        for e in bits(rng.getrandbits(n)):
            if f(init | e) == g(init | e) == init.bit_count()+1:
                init |= e
        exercise(n, f, g, r, params, custom=omit_random if t % 3 == 0 else None, initial=init)
        solver, calls = counted(n, f, g, Audit(n, f, g, r, params))
        out = solver.solve_below(params)
        assert calls[0] == out.total_queries
        verify(n, f, g, out, r)
        tally["mixed inputs"] += 1


def paths(count, repeat):
    early, rest = [], []
    off = 0
    for j in range(1, count+1):
        for _ in range(repeat):
            early.extend((off+i+1, off+i) for i in range(j))
            rest.extend((off+i, off+i) for i in range(j+1))
            off += j+1
    edges = early + rest
    return (len(edges), off, binary_rank([1 << x for x, y in edges]),
            binary_rank([1 << y for x, y in edges]))


def structured():
    for order, copies in [(3, 2), (6, 1), (9, 3), (12, 2)]:
        n, r, f, g = paths(order, copies)
        for p in [None, Parameters(7, 10, 2, 3, 8, 3, 12),
                  Parameters(1, 2*order+4, 2, 1, 1)]:
            solver, calls = counted(n, f, g)
            out = solver.solve_below(p)
            verify(n, f, g, out, r)
            assert calls[0] == out.total_queries
            tally["path families"] += 1
            if p is not None and p.L == 1:
                assert solver.stats["gains"] == order*copies
            print(f"Paths n={n:3}, r={r:3}, queries={calls[0]:6}, "
                  f"price gains={solver.stats['gains']:2}, "
                  f"partial calls={solver.stats.get('partial', 0):3}, "
                  f"phase distances={[d for d, w in out.phases]}", flush=True)
    # n much greater than r, with many irrelevant elements.
    for n in [137, 1024, 10001]:
        f = lambda x: bool(x & 3)+bool(x & 4)
        g = lambda x: bool(x & 5)+bool(x & 2)
        solver, calls = counted(n, f, g)
        out = solver.solve_below()
        assert out.total_queries == calls[0]
        verify(n, f, g, out, 2)
        tally["large n/r tests"] += 1


def param_checks():
    for k in [2, 3, 5, 40]:
        for t in [0, 1, 2, 3, 17, 173, 1024, 10**45, 7**88]:
            for delta in [-1, 0, 1]:
                x = t**k+delta
                if x >= 0:
                    a = floor_root(x, k)
                    assert a**k <= x < (a+1)**k
    for r in [1, 2, 3, 16, 31, 201, 10**6, 10**24, 2**255]:
        for n in [r, 2*r, 100*r, r*r]:
            R = 2*r
            P = parameters(n, R)
            assert (P.b-1)**40 < R <= P.b**40
            assert P.m0**5 * R**3 >= n**5 and P.m0 >= P.b**7
            if P.m0 > P.b**7:
                assert (P.m0-1)**5 * R**3 < n**5
    print("Integer parameter checks passed.", flush=True)


if __name__ == "__main__":
    param_checks()
    detector_checks()
    partial_checks()
    exhaustive()
    random_tests()
    structured()
    for key, value in sorted(tally.items()):
        print(f"{key:28} {value:10,}")
    assert tally["charged reports"] and tally["swap witnesses"]
    print(f"Passed in {monotonic()-start:.2f}s. External validation calls excluded.")

