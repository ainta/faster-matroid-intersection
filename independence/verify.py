"""Independent finite checks for the proof and the oracle implementation.

Run with no flags for standard checks, or --full for n <= 5 labelled
matroids, extensive randomized tests, and full traversal of 3-by-2 graphs.
None of the finite experiments establishes the query exponent.
"""
import argparse
from collections import Counter, deque
from itertools import combinations, product
import random

from shortcuts import (Graph, Plan, bits, closure, mask, path_in, reached_from,
                       search, transpose)
from intersection import Instance, certify, solve

STRESS = Plan(2, (1, 5), (1, 3), visit_cap=1000000)


def distances(adj, s, U, radius=10**9):
    todo = deque([s])
    ds = {s: 0}
    while todo:
        v = todo.popleft()
        if ds[v] >= radius:
            continue
        for w in bits(adj[v] & U):
            if w not in ds:
                ds[w] = ds[v] + 1
                todo.append(w)
    return ds


def hidden(adjacency, cols, explicit):
    rev = transpose(adjacency)
    return Graph(len(adjacency), cols,
                 lambda y, U, out: bool((adjacency if out else rev)[y] & U),
                 explicit)


def check_graph(adjacency, cols, explicit, rng, stats):
    g = hidden(adjacency, cols, explicit)
    reference = [x | y for x, y in zip(adjacency, explicit)]
    full_tc = closure(reference)
    stats["graphs"] += 1
    # Arbitrary induced subgraph, overlapping pivot frontiers and same-side arcs.
    U = (rng.getrandbits(g.N) & g.all) or g.all
    pivots = U & (rng.getrandbits(g.N) or g.all) or U
    radius = rng.randint(1, 8)
    domains = {z: ((rng.getrandbits(g.N) & U) | (1 << z)) for z in bits(pivots)}
    for reverse in (False, True):
        partial = explicit.copy()
        old = g.stats.calls
        got = search(g, U, pivots, radius, reverse,
                     transpose(explicit) if reverse else explicit, partial, domains)
        A = transpose(reference) if reverse else reference
        for z in bits(pivots):
            assert got[z] == distances(A, z, domains[z], radius)
            assert got[z] == distances(transpose(partial) if reverse else partial,
                                       z, domains[z], radius)
            stats["pivot_searches"] += 1
        visits = sum(map(len, got.values()))
        assert g.stats.calls - old <= (U.bit_count()*radius +
                                        8 * visits * (2*g.N).bit_length())
        assert all(not (x & ~y) for x, y in zip(partial, reference))

    # Every recovered path is built from genuine base edges.
    s = rng.randrange(g.N)
    F, known = reached_from(g, s, rng, STRESS)
    assert F == mask(distances(reference, s, g.all)) == full_tc[s]
    assert all(not (x & ~y) for x, y in zip(known, reference))
    assert mask(distances(known, s, g.all)) == F
    for v in bits(F):
        p = path_in(known, s, v)
        assert p and all(reference[a] >> b & 1 for a, b in zip(p, p[1:]))
    stats.update(vars(g.stats))


def graphs(rng, full):
    stats = Counter()
    # All directed bipartite 3-column by 2-row graphs.
    m = 3 if full else 2
    n = m + 2
    bases = [(x, y) for x in range(m) for y in range(m, n)]
    arcs = bases + [(y, x) for x, y in bases]
    for code in range(1 << len(arcs)):
        A = [0] * n
        for i in bits(code):
            x, y = arcs[i]
            A[x] |= 1 << y
        check_graph(A, (1 << m) - 1, [0]*n, rng, stats)
    for _ in range(1200 if full else 120):
        n = rng.randrange(4, 56)
        X = mask(rng.sample(range(n), rng.randint(2, n-1)))
        p = rng.choice((0., .04, .12, .3, .7, 1.))
        q = rng.choice((0., .015, .05, .2))
        A, known = [0]*n, [0]*n
        for u in range(n):
            for v in range(n):
                if ((X >> u ^ X >> v) & 1) and rng.random() < p:
                    A[u] |= 1 << v
                if rng.random() < q:
                    known[u] |= 1 << v
        check_graph(A, X, known, rng, stats)
    # Chains with many backward arcs test depth. The graph has cycles.
    for n in (25, 50, 81, 120):
        X = mask(range(0, n, 2))
        A = [mask(range(1-i%2, i, 2)) for i in range(n)]
        for i in range(n-1):
            A[i] |= 1 << (i+1)
        for _ in range(6):
            check_graph(A, X, [0]*n, rng, stats)
        g = hidden(A, X, [0]*n)
        F, _ = reached_from(g, 0, rng, Plan(2, (1, 1), (1, 2), 0))
        assert F == g.all and g.stats.aborted == n-2 and g.stats.cut_rejects == n-3
        # Separately test exhaustion of a nonzero visit budget.
        F, _ = reached_from(g, 0, rng, Plan(2, (1, 1), (1, 2), 2))
        assert F == g.all and g.stats.aborted == 2*(n-2) and g.stats.cut_rejects == 2*(n-3)
        stats["deliberate_caps"] += 2
    assert stats["expanded_visits"] > 0
    return stats


def labelled(n):
    """Generate all matroids by their nonempty equal-size base families."""
    data = []
    for k in range(n+1):
        candidates = [mask(c) for c in combinations(range(n), k)]
        for subset in range(1, 1 << len(candidates)):
            fam = {candidates[j] for j in bits(subset)}
            # Verify the basis-exchange axiom.
            if not all(any((b ^ (1 << x) ^ (1 << y)) in fam for y in bits(c & ~b))
                       for b in fam for c in fam for x in bits(b & ~c)):
                continue
            table = tuple(any(not (a & ~b) for b in fam) for a in range(1 << n))
            data.append(table)
    assert len(set(data)) == len(data) == (1, 2, 5, 16, 68, 406)[n]
    return data


def brute_graph(n, A, B, S):
    s, t = n, n+1
    adj = [0] * (n+2)
    for e in bits((1 << n) - 1 - S):
        I = S | 1 << e
        if A[I]:
            adj[s] |= 1 << e
        if B[I]:
            adj[e] |= 1 << t
        for a in bits(S):
            if A[I ^ (1 << a)]:
                adj[a] |= 1 << e
            if B[I ^ (1 << a)]:
                adj[e] |= 1 << a
    return adj


def check_pair(n, A, B, rng, stats, deep=False):
    common = [x for x in range(1 << n) if A[x] and B[x]]
    optimum = max(x.bit_count() for x in common)
    M1, M2 = A.__getitem__, B.__getitem__
    seed = rng.getrandbits(32)
    result = solve(n, M1, M2, seed)
    assert result.selected.bit_count() == optimum
    assert certify(n, M1, M2, result.selected, result.cut)
    stats["pairs"] += 1
    if 8*result.counts["K"] <= (n+1).bit_length():
        assert result.counts["cut_after_short"] == 1
    for field in ("price_swaps", "short_augments", "long_augments", "dual_auction", "cut_after_short"):
        stats[field] += result.counts[field]
    if not deep:
        return
    # Start from scratch in the shortcut stage as a separate integration test.
    forced = Instance(n, M1, M2).solve(seed, plan=STRESS, auction_rounds=0, H=0)
    assert forced.selected.bit_count() == optimum
    assert certify(n, M1, M2, forced.selected, forced.cut)
    stats["stress_pairs"] += 1
    stats["forced_long_augments"] += forced.counts["long_augments"]
    stats["forced_trials"] += forced.counts["graph_trials"]
    stats["forced_expanded_visits"] += forced.counts["graph_expanded_visits"]
    for I in common:
        inst = Instance(n, M1, M2)
        graph = brute_graph(n, A, B, I)
        ds = distances(graph, n, (1 << (n+2))-1)
        limit = 2*n+2
        d = ds.get(n+1, limit)
        labels = [min(d, ds.get(e, limit)) for e in range(n+2)]
        path, clipped = inst.truncated(I, [0]*(n+2), limit)
        assert clipped == labels
        assert (path is None) == (I.bit_count() == optimum)
        if path:
            J = I ^ mask(path[1:-1])
            assert len(path) == d+1 and A[J] and B[J]
            newdist = distances(brute_graph(n, A, B, J), n, (1 << (n+2))-1)
            assert all(newdist.get(e, limit) >= val for e, val in enumerate(clipped))
            stats["checked_label_updates"] += 1
        elif n:
            W = mask(ds) & ((1 << n)-1)
            assert certify(n, M1, M2, I, W)
        stats["direct_searches"] += 1
        if n <= 4:
            # Every simple path, including paths with chords.
            known = inst.exchange_graph(I).known
            stack = [[n]]
            while stack:
                p = stack.pop()
                if p[-1] != n+1:
                    stack.extend(p+[z] for z in bits(graph[p[-1]]) if z not in p)
                    continue
                z = inst.unchord(I, p, known)
                assert all(graph[a] >> b & 1 for a, b in zip(z, z[1:]))
                assert all(not (graph[v] & mask(z[i+2:])) for i, v in enumerate(z))
                J = I ^ mask(z[1:-1])
                assert A[J] and B[J] and J.bit_count() == I.bit_count()+1
                stats["all_simple_paths"] += 1
                stats["chorded"] += len(p) > len(z)


def binary_table(columns):
    table = []
    for subset in range(1 << len(columns)):
        piv = {}
        for v in bits(subset):
            x = columns[v]
            while x and x.bit_length() in piv:
                x ^= piv[x.bit_length()]
            if not x:
                break
            piv[x.bit_length()] = x
        else:
            table.append(True)
            continue
        table.append(False)
    return table


def partition_table(n, rng):
    blocks = rng.randint(1, n)
    bins = [rng.randrange(blocks) for _ in range(n)]
    sizes = [rng.randint(0, min(3, bins.count(b))) for b in range(blocks)]
    parts = [mask(i for i, t in enumerate(bins) if t == b) for b in range(blocks)]
    return [all((s & part).bit_count() <= k for part, k in zip(parts, sizes))
            for s in range(1 << n)]


def randomized(rng, full):
    stats = Counter()
    for _ in range(900 if full else 70):
        n = rng.randint(5, 12)

        def sample():
            if rng.randrange(3) == 0:
                return partition_table(n, rng)
            d = rng.randrange(1, n+1)
            return binary_table([rng.randrange(1 << d) for _ in range(n)])

        A, B = sample(), sample()
        check_pair(n, A, B, rng, stats, deep=True)
        audit_auction(n, A, B, rng, stats)
        audit_auction(n, A, B, rng, stats, dual=True)
    return stats


def dualize(n, A):
    rank = max(s.bit_count() for s in range(1 << n) if A[s])
    base = [s for s in range(1 << n) if A[s] and s.bit_count() == rank]
    return tuple(any(not (s & b) for b in base) for s in range(1 << n))


def audit_auction(n, A, B, rng, stats, dual=False):
    """Cross-check compatibility and both potential bounds after each round."""
    m = Instance(n, A.__getitem__, B.__getitem__)
    if dual:
        A, B = dualize(n, A), dualize(n, B)
    active = (1 << n) - 1
    r = max(t.bit_count() for t in range(1 << n) if A[t] and B[t])
    K = rng.randint(1, 5)
    ranks = list(map(int, A))
    ranks[0] = 0
    for s in range(1, 1 << n):
        ranks[s] = s.bit_count() if A[s] else max(ranks[s ^ (1 << i)] for i in bits(s))
    def outside(I, pi, e):
        if I >> e & 1:
            return pi[e]
        T = I | 1 << e
        if B[T]:
            return 1
        if not B[1 << e]:
            return K+1
        return 1 + min(pi[f] for f in bits(I) if B[T ^ (1 << f)])
    def audit(old, prices, layers, I, pi):
        new = {e: outside(I, pi, e) for e in bits(active)}
        assert A[I] and B[I] and mask(pi) == I
        before_pi = {e: prices[e] for e in bits(old)}
        assert all(prices[e] == outside(old, before_pi, e) for e in bits(active))
        assert old.bit_count() <= I.bit_count()
        assert all(new[e] >= p for e, p in prices.items())
        prior1 = prior2 = 0
        f0, f1 = [], []
        for i in range(1, K+1):
            F = mask(e for e, p in new.items() if p <= i)
            eq = I & F & ~prior2
            assert ranks[prior2 | eq] == ranks[prior2] + eq.bit_count()
            assert ranks[F] <= ranks[prior1] + layers[i].bit_count()
            prior1 = mask(e for e, p in prices.items() if p <= i)
            prior2 = F
            f0.append(min(r, ranks[prior1]))
            f1.append(min(r, ranks[F]))
        assert K*f0[-1] >= (K-1)*r
        delta = sum(pi.values()) - sum(prices[e] for e in bits(old))
        assert delta == sum(v.bit_count() for v in layers.values()) - old.bit_count()
        assert delta+sum(f0)-sum(f1) >= f0[-1]-old.bit_count()
        stats["auction_rounds_checked"] += 1
    I = m.auction(K, audit=audit, dual=dual)
    assert (r - I.bit_count()) * K <= 2*r


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--only", choices=("graphs", "pairs", "random"))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    if args.only in (None, "graphs"):
        print("Directed graphs", dict(graphs(random.Random(479879), args.full)), flush=True)
    if args.only in (None, "pairs"):
        rng = random.Random(123487)
        stats = Counter()
        for n in range(6 if args.full else 5):
            mats = labelled(n)
            before = stats["pairs"]
            for A, B in product(mats, repeat=2):
                check_pair(n, A, B, rng, stats, deep=(n <= 4 or rng.randrange(40) == 0))
            print(f"n={n}, labelled matroids={len(mats)}, ordered pairs={stats['pairs']-before}",
                  flush=True)
        print("Enumerated pairs", dict(stats), flush=True)
    if args.only in (None, "random"):
        print("Random matrix and partition instances",
              dict(randomized(random.Random(677), args.full)), flush=True)
    print("All selected checks passed", flush=True)


if __name__ == "__main__":
    main()

