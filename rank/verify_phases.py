"""Enumerate every possible transition of the deterministic rank phase.

This check uses explicit exchange graphs, never the solver's searches, trees,
or path choices. With --max-n 5 it handles all labeled matroids up to five
elements and all common independent starts. It also includes longer phases.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from test_rankmi import matroids


def elements(mask):
    """Iterate singleton masks, not indices."""
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask
    yield 0


def distances(adj, start):
    layers = []
    distance = dict.fromkeys(adj, len(adj) + 1)
    frontier = start
    unseen = sum(adj) ^ start
    while frontier:
        nxt = 0
        for u in elements(frontier):
            distance[u] = len(layers)
            nxt |= adj[u]
        layers.append(frontier)
        frontier = nxt & unseen
        unseen ^= frontier
    return layers, distance


def verify(n, f, g, initial, count):
    E, s, t = (1 << n) - 1, 1 << n, 2 << n
    k = initial.bit_count()
    size = int.bit_count
    assert f(initial) == g(initial) == k

    def graph(S):
        a = dict.fromkeys(elements(E | s | t), 0)
        for y in elements(E ^ S):
            if f(S | y) > size(S):
                a[s] |= y
            if g(S | y) > size(S):
                a[y] |= t
            for x in elements(S):
                ex = (S ^ x) | y
                if f(ex) == size(S):
                    a[x] |= y
                if g(ex) == size(S):
                    a[y] |= x
        return a

    count["starts"] += 1
    adj = graph(initial)
    layer, forward = distances(adj, s)
    d = forward[t]
    if d >= len(layer):
        W = sum(layer) & E
        assert f(E ^ W) + g(W) == k
        count["cuts"] += 1
        return
    assert d % 2 == 0
    count[f"distance {d}"] += 1
    rev = dict.fromkeys(adj, 0)
    for x in adj:
        for y in elements(adj[x]):
            rev[y] |= x
    _, backward = distances(rev, t)
    pending = [0]
    reached = set()
    cached = {}

    def state(used):
        """Check local conditions, arcs and supports. Return all ranks and paths."""
        if used in cached:
            return cached[used]
        count["states"] += 1
        S = initial ^ used
        P = [used & layer[j] for j in range(d)]
        w = size(P[1])
        assert used == sum(P)
        assert all(size(z) == w for z in P[1:])
        assert size(S) == k+w == f(S) == g(S)
        assert f(initial | P[1]) == g(initial | P[-1]) == k+w
        for i in range(2, d, 2):
            assert f((initial ^ P[i]) | P[i+1]) == k
            assert g((initial ^ P[i]) | P[i-1]) == k

        a = graph(S) if used else adj
        if used:
            assert all(forward[v] + backward[v] == d for v in elements(used))
            for dist, direction in [(forward, 1), (backward, -1)]:
                label = {v: min(dist[v], d) + bool(v & used) for v in a}
                for x in a:
                    for y in elements(a[x]):
                        assert direction * (label[y] - label[x]) <= 1

        unused = [L & ~used for L in layer[:d]]
        for y in elements(unused[1]):
            assert bool(y & a[s]) == (f(initial | P[1] | y) > k+w)
        for y in elements(unused[-1]):
            assert bool(t & a[y]) == (g(initial | P[-1] | y) > k+w)
        for i in range(2, d, 2):
            for x in elements(unused[i]):
                base = initial ^ (P[i] | x)
                for y in elements(unused[i+1]):
                    assert bool(a[x] & y) == (f(base | P[i+1] | y) == k)
                for y in elements(unused[i-1]):
                    assert bool(a[y] & x) == (g(base | P[i-1] | y) == k)

        ranks = []
        frontier = s
        paths = [(s, 0)]
        for j in range(1, d):
            prev = frontier & E
            if j % 2:
                T = (initial & ~(P[j-1] | prev)) | P[j]
                assert f(T) == size(T)
                row = {Y: f(T | Y) - size(T) for Y in subsets(layer[j])}
            else:
                T = (initial ^ P[j]) | P[j-1] | prev
                assert g(T) == k
                row = {Y: size(Y & ~P[j]) + g(T & ~Y) - k
                       for Y in subsets(layer[j])}
            ranks.append(row)
            neighbor = 0
            for x in elements(frontier):
                neighbor |= a[x]
            frontier = unused[j] & neighbor
            assert frontier == sum(x for x in elements(layer[j]) if row[x] > 0)
            paths = [(v, path | v) for x, path in paths
                     for v in elements(a[x] & unused[j])]
        paths = [path for x, path in paths if a[x] & t]
        _, current = distances(a, s)
        assert current[t] >= d
        assert bool(paths) == (current[t] == d)
        assert bool(paths) == (g(initial | P[-1] | frontier) > k+w)
        cached[used] = ranks, paths
        return ranks, paths

    while pending:
        used = pending.pop()
        if used in reached:
            continue
        reached.add(used)
        before, paths = state(used)
        for path in paths:
            assert not (path & used)
            child = used | path
            after, _ = state(child)
            pending.append(child)
            count["paths"] += 1
            if used:
                count["paths after a previous augmentation"] += 1
            for f0, f1 in zip(before, after):
                loss = {Y: f0[Y] - f1[Y] for Y in f0}
                assert loss[0] == 0
                for Y in loss:
                    for x in elements(Y):
                        assert loss[Y] >= loss[Y ^ x]
                        count["marginals"] += 1


def chains(depth, width):
    """Disjoint copies of a matching path with depth old matching edges."""
    sides = [[], []]
    initial = 0
    for j in range(width):
        for i in range(depth+1):
            sides[0].append((j, i))
            sides[1].append((j, i))
            if i != depth:
                initial |= 1 << len(sides[0])
                sides[0].append((j, i+1))
                sides[1].append((j, i))
    def oracle(labels):
        return lambda mask: len({labels[x.bit_length()-1] for x in elements(mask)})
    return len(sides[0]), oracle(sides[0]), oracle(sides[1]), initial


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    parser = ArgumentParser()
    parser.add_argument("--max-n", type=int, default=4, choices=range(6))
    size_limit = parser.parse_args().max_n
    count = Counter()
    for n in range(size_limit + 1):
        functions = list(matroids(n))
        for S in range(1 << n):
            fs = [f for f in functions if f(S) == S.bit_count()]
            for f, g in product(fs, repeat=2):
                verify(n, f, g, S, count)
        print("Through n =", n, dict(count), flush=True)
    stress = Counter()
    for depth in (1, 2, 3, 5):
        for width in (2, 3, 4):
            verify(*chains(depth, width), stress)
    print("Longer phases", dict(stress))
    print("All phase invariants passed.")

