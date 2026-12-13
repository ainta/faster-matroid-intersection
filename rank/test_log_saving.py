"""Reproducible checks for log_saving.py. Use Python 3.10+ with assertions."""
from functools import lru_cache
from itertools import product, combinations
from random import Random
from time import monotonic
from below import Parameters, scatter, singletons
from log_saving import (LogSolver, checked_group, count_vector, sparse_decode,
                        sparse_partial)
from rankmi import bits, intersect
from test_rankmi import matroids, random_oracle
from test_below import Audit, paths, verify, tally

rng = Random(336011)
start = monotonic()


def detector():
    for n, width in [(1, 8), (2, 5), (3, 3), (4, 3), (6, 2), (10, 1)]:
        items = list(bits((1 << n)-1))
        for target in product(range(1 << width), repeat=n):
            result = count_vector(items, width, lambda m: scatter(m, target), True)
            assert tuple(result) == target
            tally["integer vectors"] += 1
    for _ in range(80):
        n, width = rng.randint(1, 175), rng.randint(1, 9)
        x = [rng.getrandbits(width) for _ in range(n)]
        items = list(bits((1 << n)-1))
        y = count_vector(items, width, lambda m: scatter(m, x), True)
        assert y == x
        tally["integer vectors"] += 1
    for n in range(1, 15):
        items = list(bits((1 << n)-1))
        for x in range(1 << n):
            assert sparse_decode(items, lambda m: (m & x).bit_count()) == x
            tally["exhaustive Boolean vectors"] += 1
    stats = {}
    for n in range(1, 6):
        for f in matroids(n):
            for V in range(1, 1 << n):
                items = list(bits(V))
                assert checked_group(items, f, stats) == singletons(V, f)
                tally["all restricted ranks"] += 1
    assert stats["fallbacks"] > 0
    print("Checked decoding on all restrictions through n=5", stats, flush=True)

    n = 4096
    items = list(bits((1 << n)-1))
    for s in (0, 3, 32, 65, 128, 512, 1024, 2048, 3072, 3950, 4095, 4096):
        target = sum(rng.sample(items, s))
        calls = 0
        def ask(m):
            nonlocal calls
            calls += 1
            return (m & target).bit_count()
        stats = {}
        assert checked_group(items, ask, stats) == target
        assert calls < n and not stats.get("fallbacks")
        print(f"{n} modular bits, weight {s:4}, {calls:4} calls with verification",
              flush=True)
        tally["large modular groups"] += 1


def partial():
    n, b = 640, 2
    E = (1 << n)-1
    # Three rare parallel classes, a large class and loops.
    groups = [1, 6, 0x7f8, (E ^ 0x7ff) & ((1 << (n-40))-1)]
    h = lambda x: sum(bool(x & m) for m in groups)
    for _ in range(480):
        stats = {}
        P = sparse_partial(E, h, b, rng, 320, 23, stats)
        Z = E ^ P
        assert not P & ~sum(groups) and h(Z) < 2*b
        assert all(not Z & m or (Z & m).bit_count() >= n//b**5 for m in groups)
        tally["drops in thinning checks"] += stats.get("thinning drops", 0)
        tally["flat density checks"] += 1
    assert tally["drops in thinning checks"]
    for n in (257, 1024, 4096):
        E = (1 << n)-1
        for pct in (0, 1, 12, 47, 80, 98, 100):
            marked = sum(rng.sample(list(bits(E)), n*pct//100))
            f = lambda x: (x & marked).bit_count()
            stats = {}
            P = sparse_partial(E, f, 2, rng, 320, 128, stats)
            assert not P & ~marked and f(E ^ P) < 4 and not stats.get("fallbacks")
            tally["modular partial calls"] += 1


def counted(n, f, g):
    calls = [0]
    def wrap(h):
        def rank(x):
            assert 0 <= x < 1 << n
            calls[0] += 1
            return h(x)
        return rank
    return LogSolver(n, wrap(f), wrap(g), rng), calls


def audit_stage(n, f, g, r, initial, params, budget):
    cap = initial.bit_count()+budget
    ff = lambda x: min(cap, f(x))
    gg = lambda x: min(cap, g(x))
    observer = Audit(n, ff, gg, min(cap, r), params, params.L == 1)
    solver, calls = counted(n, f, g)
    S = solver.stage(initial, 2*r, params, budget, observer)
    assert f(S) == g(S) == S.bit_count()
    assert initial.bit_count() <= S.bit_count() <= min(cap, r)
    assert sum(solver.counts.values()) == calls[0]
    tally["audited truncated stages"] += 1
    tally["audited partial calls"] += solver.stages[0][-1].get("partial calls", 0)
    out = solver.solve(S)
    verify(n, f, g, out, r)
    assert out.total_queries == calls[0]
    if S.bit_count() < r:
        tally["successful repairs"] += 1
    if cap < r:
        tally["caps below true optimum"] += 1


def solve(n, f, g, r, schedule=None, threshold=None):
    solver, calls = counted(n, f, g)
    out = solver.solve_log(schedule, threshold)
    verify(n, f, g, out, r)
    assert out.total_queries == calls[0]
    tally["completed schedules" if schedule is not None else "default solves"] += 1
    tally["price stages in solves"] += len(solver.stages)
    tally["multiple stages in a solve"] += len(solver.stages) > 1
    return solver.stages, out


def exhaustive():
    for n, num in enumerate([1, 2, 5, 16, 68, 406]):
        functions = list(matroids(n))
        assert len(functions) == num
        for f in functions:
            for g in functions:
                r = max(x.bit_count() for x in range(1 << n)
                        if x.bit_count() == f(x) == g(x))
                solve(n, f, g, r)
                tally["exhaustive pairs"] += 1
                if n <= 4:
                    p = Parameters(1, 6, 2, 3, 0, 5, 4)
                    audit_stage(n, f, g, r, 0, p, rng.randint(0, n))
        print(f"n={n}, all {num**2} ordered pairs, through {monotonic()-start:.1f}s",
              flush=True)


def random_tests():
    for t in range(1200):
        n = rng.randint(3, 33)
        f, g = random_oracle(n), random_oracle(n)
        if t % 6 == 0:
            n = 8
            order = list(bits(255))
            rng.shuffle(order)
            pairs = [order[j] | order[j+1] for j in (0, 2, 4, 6)]
            special = {pairs[a] | pairs[b] for a, b in combinations(range(4), 2)
                       if (a, b) != (2, 3)}
            f = lambda x: min(4, x.bit_count())-(x in special)
            g = random_oracle(n)
            tally["Vamos inputs"] += 1
        f, g = lru_cache(None)(f), lru_cache(None)(g)
        r = intersect(n, f, g).common.bit_count()
        S = 0
        for e in bits(rng.getrandbits(n)):
            if f(S | e) == g(S | e) == S.bit_count()+1:
                S |= e
        p = Parameters(1, rng.randint(3, 12), 2, rng.randint(1, 5), 0, 5, 9)
        audit_stage(n, f, g, r, S, p, rng.randint(0, r+1))
        solve(n, f, g, r)
        solve(n, f, g, r, [p], 1)


def structured():
    for order, copies in ((3, 2), (6, 1), (8, 3), (10, 2), (14, 1)):
        n, r, f, g = paths(order, copies)
        settings = [Parameters(1, D, 2, 5, 0, 6, 16) for D in (2, 4, 8, 16, 32)]
        for params, threshold in [(None, None), (settings, 1), (settings[:2], 7)]:
            stages, out = solve(n, f, g, r, params, threshold)
            print(f"Paths n={n:3}, r={r:3}, calls={out.total_queries:6}, "
                  f"sizes={[a[3] for a in stages]}, phases={out.phases}", flush=True)
        if order <= 8:
            audit_stage(n, f, g, r, 0, settings[-1], r)
        # Add incompatible coloops to make the optimum smaller than both full ranks.
        ff = lambda x: f(x & ((1 << n)-1)) + ((x >> n) & 1)
        gg = lambda x: g(x & ((1 << n)-1)) + ((x >> (n+1)) & 1)
        solve(n+2, ff, gg, r)
    for n in (130, 1024, 10001):
        f = lambda x: sum(bool(x & m) for m in (3, 4, 8, 16, 32, 64))
        g = lambda x: sum(bool(x & m) for m in (5, 2, 8, 16, 32, 64))
        solve(n, f, g, 6)
        tally["large n/r tests"] += 1


if __name__ == "__main__":
    detector()
    partial()
    exhaustive()
    random_tests()
    structured()
    assert tally["multiple stages in a solve"] and tally["swap witnesses"]
    assert tally["charged reports"] and tally["successful repairs"]
    for key, value in sorted(tally.items()):
        print(f"{key:29} {value:10,}")
    print(f"Passed in {monotonic()-start:.2f}s. External validation calls excluded.")
