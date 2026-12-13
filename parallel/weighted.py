"""Weighted version of smoothing, price rounding and exact completion.

The code is intended for small tests. Real-valued displacements use
floats. Integral prices, their rounding, all exchange lengths and the
optimality certificate use exact arithmetic, including for large weights.
Only _driver in smoothing.py queries the oracles. These routines have
no asymptotic sample or time cutoffs. Each yielded list is one batch.
"""
from collections import Counter
from fractions import Fraction
import heapq
from math import ceil, floor
import math
import random

from exchange import items, mask_of, parallel
from smoothing import Greedy, _driver, _stage, _sides, noise, fit, round_rules


def priority(integer_part, c, xi, delta):
    """Never cast the integer offsets to floats."""
    def key(i):
        shift = c[i] + xi[i]*delta
        whole = floor(shift)
        return -(integer_part[i]+whole), -(shift-whole)
    return tuple(sorted(range(len(c)), key=key))


def snap(base, u, p, h, radius):
    """Choose complementary shifts by minimizing the boundary count."""
    n = len(p)
    u = list(map(Fraction, u))
    p = list(map(Fraction, p))
    assert all(0 <= x < 1 for x in u)
    fractions = _sides(u, p)
    def decompose(j):
        t = Fraction(2*j+1, 2*h)
        rounded = [[], []]
        bad = 0
        for s, offset in enumerate((t, 1-t)):
            for i in range(n):
                y = fractions[s][i] + offset
                m = floor(y)
                rounded[s].append(base[s][i]+m)
                bad += min(y-m, m+1-y) <= radius
        return bad, j, rounded
    count, j, rounded = min(decompose(k) for k in range(h))
    assert all(x+y-a-b in (0,1) for x,y,a,b in zip(*rounded, *base))
    assert count*h <= 2*n*(2*h*radius+2)
    return rounded, count, j


def _step(oracle, base, r, rng, h, steps, samples, prepare):
    n = 2*r
    u, p = [rng.random() for _ in range(n)], [0.0]*n
    def shifted_order(s, c, xi, delta):
        return priority(base[s], c, xi, delta)
    for k in range(h.bit_length()):
        p = yield from _stage(oracle, r, rng, u, p, h, 1/(1<<k), steps,
                              samples, prepare, shifted_order)
        oracle.stats['stages'] += 1
    c = _sides(u, p)
    seq = [[shifted_order(s, c[s], [noise(rng) for _ in u], 1/h)
            for _ in range(samples)] for s in (0, 1)]
    bases = yield from parallel(oracle.many(s, seq[s], r, [None]*samples)
                                for s in (0, 1))
    rules = [fit(n, orders, bs) for orders, bs in zip(seq, bases)]
    target = round_rules(n, samples, rules)
    # Use the integer radius parameter from the note. In small examples
    # every coordinate can count as exceptional.
    radius = Fraction(ceil(10*math.log(2*n)), h)
    costs, count, _ = snap(base, u, p, h, radius)
    oracle.stats['exceptional'] += count
    oracle.stats['trials'] += 1
    def order(s):
        return tuple(sorted(range(n), key=lambda i: (
            -costs[s][i], -((target[s] >> i) & 1))))
    A, B = yield from parallel(oracle.get(s, order(s), r) for s in (0, 1))
    assert A.bit_count() == B.bit_count() == r
    return A, B, costs[0], costs[1]


def _complete(A, B, a, b, stats, rank_mode, audit):
    n = len(a)
    r = n//2
    full = (1<<n)-1
    def raised():
        for i in items(A):
            for j in items(full ^ A):
                yield 0, i, j, a[i]-a[j]
        for i in items(full ^ B):
            for j in items(B):
                yield 1, i, j, b[j]-b[i]
    while A != B:
        arcs = list(raised())
        batch = [(s, (B if s else A) ^ (1<<i) ^ (1<<j))
                 for s, i, j, _ in arcs]
        ok = yield batch
        adj = [[] for _ in range(n)]
        for (s,i,j,w), yes in zip(arcs, ok):
            if yes == r if rank_mode else yes:
                assert w >= 0
                adj[i].append((w,j,s))
        dist = [(math.inf, 0)]*n
        pred = [None]*n
        todo = []
        for i in items(A & ~B):
            dist[i] = (0,0)
            heapq.heappush(todo, (0,0,i))
        while todo:
            z,k,i = heapq.heappop(todo)
            if (z,k) != dist[i]:
                continue
            for w,j,s in adj[i]:
                new = z+w, k+1
                if new < dist[j]:
                    dist[j], pred[j] = new, (i,s)
                    heapq.heappush(todo, (*new, j))
        end = min(items(B & ~A), key=dist.__getitem__)
        length, hops = dist[end]
        assert length < math.inf
        stats['paths'] += 1
        stats['long_paths'] += hops > 1
        stats['max_hops'] = max(stats['max_hops'], hops)
        z = [min(length, d) for d,_ in dist]
        a = [x+d for x,d in zip(a,z)]
        b = [x-d for x,d in zip(b,z)]
        if audit:
            audit(A, B, a, b)
        before = (A & ~B).bit_count()
        while pred[end] is not None:
            i,s = pred[end]
            assert (b if s else a)[i] == (b if s else a)[end]
            if s == 0:
                A ^= (1<<i) | (1<<end)
            else:
                B ^= (1<<i) | (1<<end)
            end = i
        assert (A & ~B).bit_count() == before-1
        if audit:
            audit(A, B, a, b)
    return A, a, b


def _plan(weights, rank_mode, rng, stats, samples, h, steps,
          trials, prepare, audit, greedy_audit):
    r = len(weights)
    n = 2*r
    if not r or max(weights) <= 0:
        return 0
    oracle = Greedy(n, rank_mode, stats, rng.getrandbits(64), greedy_audit)
    D = 1 << r.bit_length()
    scaled = [D*max(0,w) for w in weights] + [0]*r
    a = [0]*n
    for k in reversed(range(max(scaled).bit_length())):
        target = [w >> k for w in scaled]
        a0 = [2*z for z in a]
        b0 = [x-y for x,y in zip(target, a0)]
        rows = yield from parallel(_step(oracle, (a0,b0), r, random.Random(
            rng.getrandbits(64)), h, steps, samples, prepare) for _ in range(trials))
        A,B,a,b = min(rows, key=lambda row: (row[0] ^ row[1]).bit_count())
        assert all(x+y-t in (0,1) for x,y,t in zip(a,b,target))
        if audit:
            audit(A, B, a, b)
        stats['scales'] += 1
        stats['deficit'] += (A & ~B).bit_count()
        Z,a,b = yield from _complete(A,B,a,b,stats,rank_mode,audit)
        assert all(x+y-t in (0,1) for x,y,t in zip(a,b,target))
    return Z & mask_of(i for i,w in enumerate(weights) if w >= 0)


def _solve(weights, f, g, rank_mode, seed=90411, samples=8, h=None,
           steps=None, trials=1, prepare=None, audit=None, greedy_audit=None):
    weights = tuple(weights)
    if not all(isinstance(w,int) for w in weights):
        raise ValueError('Weights must be integers.')
    r = len(weights)
    if h is None:
        h = 1
        while (h*h < 2*r if rank_mode else h**11 < (2*r)**4):
            h *= 2
    if steps is None:
        steps = 3*h
    if h < 1 or h & (h-1) or steps < 1 or samples < 1 or trials < 1:
        raise ValueError('Use a power of two h and positive counts.')
    if prepare is None:
        prepare = not rank_mode
    real = (1<<r)-1
    def oracle(z):
        if rank_mode:
            return lambda x: min(r, z(x & real)+(x >> r).bit_count())
        return lambda x: x.bit_count() <= r and z(x & real)
    stats = Counter()
    plan = _plan(weights, rank_mode, random.Random(seed), stats, samples, h,
                 steps, trials, prepare, audit, greedy_audit)
    answer = _driver(plan, (oracle(f),oracle(g)), stats)
    assert stats['deficit'] == stats['paths']
    return answer, stats


def solve(weights, independent_one, independent_two, **options):
    """Maximum total weight over common independent sets on the input labels."""
    return _solve(weights, independent_one, independent_two, False, **options)


def solve_rank(weights, rank_one, rank_two, **options):
    """Same solver with rank oracles on the original ground set."""
    return _solve(weights, rank_one, rank_two, True, **options)


if __name__ == '__main__':
    edges = [(0,0), (0,1), (1,0), (1,1)]
    w = [5,7,6,0]
    def ranks(s):
        return lambda b: len({edges[i][s] for i in items(b)})
    def ind(s):
        return lambda b: ranks(s)(b) == b.bit_count()
    for solver, fun in ((solve_rank,ranks), (solve,ind)):
        Z,info = solver(w, fun(0), fun(1), h=2, samples=4, steps=3)
        assert Z == 6
        print(solver.__name__, [edges[i] for i in items(Z)],
              'weight', sum(w[i] for i in items(Z)), dict(info))

