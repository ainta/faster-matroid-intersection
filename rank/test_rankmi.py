"""Check the deterministic rank algorithm of Section 4. Requires only Python 3.10+."""
import itertools
import random
import time
import math
from rankmi import Solver, bits, intersect, best_orientation

rng = random.Random(601913)
counts = {}
peak = (0.0, None)


def check(n, f, g, initial=0, category="sample", brute=False):
    global peak
    E = (1 << n) - 1
    assert f(initial) == g(initial) == initial.bit_count()
    res = intersect(n, f, g, initial)
    I, A = res.common, res.first_side
    k = I.bit_count()
    assert f(I) == g(I) == k == f(A) + g(E ^ A), (category, n, initial, res)
    assert initial.bit_count() + sum(a for d, a in res.phases) == k
    assert all(a[0] < b[0] for a, b in zip(res.phases, res.phases[1:]))
    if brute:
        opt = max(x.bit_count() for x in range(E+1) if f(x) == g(x) == x.bit_count())
        assert opt == k
    ratio = res.total_queries / max(1, n * math.sqrt(1+k))
    if ratio > peak[0]:
        peak = ratio, (category, n, k, res.phases)
    counts[category] = counts.get(category, 0) + 1
    return res


def matroids(n):
    """Enumerate labeled matroids through the equicardinal basis axiom."""
    for k in range(n+1):
        candidates = [x for x in range(1 << n) if x.bit_count() == k]
        for mask in range(1, 1 << len(candidates)):
            Bs = {candidates[b.bit_length()-1] for b in bits(mask)}
            if all(any((a ^ e) | u in Bs for u in bits(b & ~a))
                   for a in Bs for b in Bs for e in bits(a & ~b)):
                table = tuple(max((b & x).bit_count() for b in Bs) for x in range(1 << n))
                yield table.__getitem__


def run_orientation_checks(n, f, g):
    E = (1 << n) - 1
    calls = 0
    def wrap(h):
        def counted(x):
            nonlocal calls
            calls += 1
            return h(x)
        return counted
    out = best_orientation(n, wrap(f), wrap(g))
    assert calls == out.total_queries
    I, A = out.common, out.first_side
    assert f(I) == g(I) == I.bit_count() == f(A) + g(E ^ A)
    key = 'primal or dual wrapper'
    counts[key] = counts.get(key, 0) + 1


def exhaustive():
    for n, num in enumerate([1, 2, 5, 16, 68, 406]):
        fs = list(matroids(n))
        assert len(fs) == num
        for f in fs:
            for g in fs:
                check(n, f, g, category="all ordered pairs n<=5", brute=True)
                run_orientation_checks(n, f, g)
                if n <= 4:
                    for s in range(1, 1 << n):
                        if s.bit_count() == f(s) == g(s):
                            check(n, f, g, s, category="all nonempty starts n<=4", brute=True)
        print(f"n={n}, verified {num**2} ordered pairs", flush=True)


def binary_rank(cols):
    def rank(x):
        pivots = {}
        while x:
            j = (x & -x).bit_length() - 1
            x ^= 1 << j
            v = cols[j]
            while v:
                row = v.bit_length() - 1
                if row not in pivots:
                    pivots[row] = v
                    break
                v ^= pivots[row]
        return len(pivots)
    return rank


def random_oracle(n):
    k = rng.randint(max(1, n//4), n)
    kind = rng.randrange(4)
    if kind == 0:
        return binary_rank([rng.randrange(1 << k) for i in range(n)])
    if kind == 1:
        return binary_rank([(1 << rng.randrange(k)) ^ (1 << rng.randrange(k)) for i in range(n)])
    if kind == 2:
        return binary_rank([1 << rng.randrange(k) for i in range(n)])
    # Partition matroid with general capacities, followed by truncation.
    bins = [0] * (1 + int(math.sqrt(n)))
    for j in range(n):
        bins[rng.randrange(len(bins))] |= 1 << j
    caps = [(m, rng.randint(0, m.bit_count())) for m in bins]
    return lambda x: min(k, sum(min(c, (x & m).bit_count()) for m, c in caps))


def random_tests():
    for it in range(4000):
        n = rng.randint(2, 45)
        f, g = random_oracle(n), random_oracle(n)
        initial = 0
        ids = list(range(n))
        rng.shuffle(ids)
        for j in ids[:rng.randrange(n+1)]:
            y = initial | (1 << j)
            if f(y) == g(y) == y.bit_count():
                initial = y
        run_orientation_checks(n, f, g)
        check(n, f, g, initial, "mixed random instances", brute=(n <= 9))


def vamos():
    # A,B,C,D are pairs. Every union of two pairs except CD is a circuit-hyperplane.
    def make(blocks):
        avoid = {blocks[a] | blocks[b] for a, b in itertools.combinations(range(4), 2)
                 if (a, b) != (2, 3)}
        return lambda x: min(4, x.bit_count()) - (x in avoid)
    for _ in range(300):
        p = [1 << j for j in range(8)]
        rng.shuffle(p)
        f = make([p[i] | p[i+1] for i in range(0, 8, 2)])
        g = random_oracle(8)
        check(8, f, g, category="Vamos plus another matroid", brute=True)


def paths(order, multiplicity):
    # A disjoint union of paths with j initially matched and j+1 unmatched edges.
    early, rest = [], []
    off = 0
    for j in range(1, order+1):
        for _ in range(multiplicity):
            early.extend((off+i+1, off+i) for i in range(j))
            rest.extend((off+i, off+i) for i in range(j+1))
            off += j+1
    es = early + rest
    f = binary_rank([1 << x for x, _ in es])
    g = binary_rank([1 << y for _, y in es])
    res = check(len(es), f, g, category="path families")
    assert res.phases == [(2, len(early))] + [(2*j+2, multiplicity) for j in range(1, order+1)]
    return len(es), res.common.bit_count(), res.total_queries


if __name__ == "__main__":
    t = time.time()
    exhaustive()
    random_tests()
    vamos()
    for j, mult in [(3, 1), (6, 4), (10, 1), (16, 1), (20, 1), (8, 9)]:
        print("paths (order, multiplicity, n, r, calls)", j, mult, *paths(j, mult), flush=True)
    print(counts, "total", sum(counts.values()))
    print("max observed calls/(n sqrt(r+1))", peak)
    print("Checks passed in %.2fs" % (time.time() - t))
