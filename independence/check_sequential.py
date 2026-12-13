"""Finite checks for sequential.py. Run with --full for every pair through n=5."""
import argparse
from collections import Counter
from itertools import product
import random

from sequential import Sequential, certify, shortcut_search, solve
from shortcuts import Graph, Plan, bits, mask, path_in
from verify import binary_table, brute_graph, distances, labelled, partition_table


def potential(I, prices, K, r, rank, B):
    """Check both auction invariants independently using a rank table."""
    score = 0
    assert all(0 <= p <= K for p in prices)
    assert all(prices[e] < K for e in bits(I))
    for j in range(K):
        below = mask(e for e, p in enumerate(prices) if p < j)
        tier = mask(e for e, p in enumerate(prices) if p == j)
        above = mask(e for e, p in enumerate(prices) if p > j)
        assert rank[below | (I & tier)] == rank[below] + (I & tier).bit_count()
        high = I & ~below
        assert all(not B[high | (1 << e)] for e in bits(above & ~high))
        f = min(r, rank[below | tier])
        score += r - f + high.bit_count()
    assert K*f >= (K-1)*r
    assert 0 <= score <= 2*r*K
    return score, f


def auction(n, A, B, r, K, stats):
    task = Sequential(n, A.__getitem__, B.__getitem__)
    rank = [0] * (1 << n)
    for s in range(1, 1 << n):
        rank[s] = s.bit_count() if A[s] else max(rank[s ^ (1 << e)] for e in bits(s))
    I, prices = 0, (0,) * n
    value, top = potential(I, prices, K, r, rank, B)
    for _ in range(2*K*K):
        before = task.counts["queries"]
        J, new = task.bid_round(I, prices, K)
        assert task.counts["queries"] - before <= 5*n
        assert A[J] and B[J] and J.bit_count() >= I.bit_count()
        for e, p in enumerate(prices):
            high = mask(x for x in bits(J) if prices[x] >= p)
            expected = p + int(p < K and not B[high | (1 << e)])
            assert new[e] == expected
        next_value, next_top = potential(J, new, K, r, rank, B)
        assert next_value - value >= top - I.bit_count()
        stats["rounds_checked"] += 1
        if (I, prices) == (J, new):
            break
        I, prices = J, new
        value, top = next_value, next_top
    assert K*(r-I.bit_count()) <= 2*r
    stats["auctions_checked"] += 1


def check_pair(n, A, B, rng, stats, audit):
    common = [S for S in range(1 << n) if A[S] and B[S]]
    r = max(S.bit_count() for S in common)
    tally = 0

    def oracle(table):
        def independent(S):
            nonlocal tally
            tally += 1
            assert 0 <= S < 1 << n
            return table[S]
        return independent

    result = solve(n, oracle(A), oracle(B), seed=rng.getrandbits(64))
    S, W, c = result.selected, result.cut, result.counts
    assert tally == c["queries"] == sum(c[x+"_queries"] for x in
        ("setup", "auction", "short", "finish", "certificate"))
    assert S.bit_count() == r and certify(n, A.__getitem__, B.__getitem__, S, W)
    assert c["greedy_size"] <= r <= 2*c["greedy_size"]
    assert (c["K"]-1)**3 <= c["greedy_size"] < c["K"]**3
    assert c["K"]*(r-c["auction_size"]) <= 2*r
    assert c["auction_queries"] <= 5*n*c["auction_rounds"]
    assert c["auction_rounds"] <= 2*c["K"]**2
    assert c["long_augments"] <= 2*c["K"]//(n+1).bit_length()
    stats["pairs"] += 1
    stats["short_augments"] += c["short_augments"]
    if not audit:
        return

    auction(n, A, B, r, rng.randint(1, 7), stats)
    task = Sequential(n, A.__getitem__, B.__getitem__)
    I = rng.choice(common)
    graph = brute_graph(n, A, B, I)
    path, cut = task.augment_or_cut(I, rng, 2)
    if path is None:
        assert I.bit_count() == r and certify(n, A.__getitem__, B.__getitem__, I, cut)
        assert cut == mask(distances(graph, n, (1 << (n+2))-1)) & task.full
    else:
        assert I.bit_count() < r and path[0] == n and path[-1] == n+1
        assert all(graph[a] >> b & 1 for a, b in zip(path, path[1:]))
        assert all(not (graph[v] & mask(path[j+2:])) for j, v in enumerate(path))
        J = I ^ mask(path[1:-1])
        assert A[J] and B[J] and J.bit_count() == I.bit_count()+1
        stats["forced_augments"] += 1
    stats["forced_searches"] += 1
    path, cut = task.augment_or_cut(S, rng, 2, certificate=True)
    assert path is None and certify(n, A.__getitem__, B.__getitem__, S, cut)
    assert task.counts["certificate_scans"] == 1
    stats["direct_certificates"] += 1


def fallback():
    """Force three aborted trials and three failed checks on an alternating chain."""
    n = 19
    columns = mask(range(0, n, 2))

    def test(y, group, outgoing):
        x = y+1 if outgoing else y-1
        return bool(group >> x & 1)

    g = Graph(n, columns, test)
    plan = Plan(2, (1, 1), (1, 1), visit_cap=0)
    reached, adj = shortcut_search(g, 0, random.Random(120), plan, 3)
    assert g.stats.trials == g.stats.aborted == g.stats.cut_rejects == 3
    assert reached == (1 << n)-1 and path_in(adj, 0, n-1) == list(range(n))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    full = parser.parse_args().full
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = random.Random(8941)
    stats = Counter()
    for n in range(6 if full else 5):
        tables = labelled(n)
        for A, B in product(tables, repeat=2):
            check_pair(n, A, B, rng, stats, n <= 4 or rng.randrange(40) == 0)
        print(f"n={n} matroids={len(tables)} ordered_pairs={len(tables)**2}", flush=True)
    print("All labeled pairs", dict(stats), flush=True)

    stats = Counter()
    for _ in range(900 if full else 70):
        n = rng.randint(5, 12)

        def sample():
            if rng.randrange(3) == 0:
                return partition_table(n, rng)
            d = rng.randint(1, n)
            return binary_table([rng.randrange(1 << d) for _ in range(n)])

        check_pair(n, sample(), sample(), rng, stats, True)
    print("Random binary and partition pairs", dict(stats), flush=True)
    fallback()
    print("Verified deterministic fallback after three aborted trials.")
    print("All sequential checks passed.")


if __name__ == "__main__":
    main()
