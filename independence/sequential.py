"""Sequential solver with two levels of pivot sampling. Only independence queries are used.

Subsets are integer bit masks. The predicate arguments to solve receive a
single mask each. The output contains a maximum common independent set, a
cut certifying its size and a breakdown of the oracle calls.
"""
from __future__ import annotations

import random
from intersection import Instance, Oracle, Solution, certify
from shortcuts import (Graph, Plan, bits, closure, cube_ceiling, mask, path_in,
                       search, transpose, trial)


def read_all(g: Graph, source: int):
    """Read all hidden arcs by singleton queries and finish by ordinary BFS."""
    adj = g.known.copy()
    for y in bits(g.rows):
        for x in bits(g.columns):
            if g.test(y, 1 << x, False):
                adj[x] |= 1 << y
            if g.test(y, 1 << x, True):
                adj[y] |= 1 << x
    seen = front = 1 << source
    while front:
        nxt = 0
        for x in bits(front):
            nxt |= adj[x]
        front = nxt & ~seen
        seen |= front
    return seen, adj


def shortcut_search(g: Graph, source: int, rng, plan: Plan, rounds: int):
    """Keep original witnesses separately from their transitive closure.

    A check after each trial permits early termination. Failure of a check
    never discards a reachable vertex. The final fallback is deterministic.
    """
    learned = g.known.copy()
    adj = g.known.copy()
    for _ in range(rounds):
        new = trial(g, plan, rng, adj, transpose(adj))
        if new is not None:
            for x in range(g.N):
                learned[x] |= new[x]
            adj = closure(learned)
        dist = search(g, g.all, 1 << source, plan.B, False, adj, learned)
        reached = mask(dist[source])
        if g.verify(reached):
            return reached, learned
        g.stats.cut_rejects += 1
    return read_all(g, source)


class Sequential(Instance):
    def bid_round(self, I: int, prices: tuple[int, ...], K: int):
        """Every test below uses the prices at the start of the round."""
        self.stage = "auction"
        tiers = [0] * (K + 1)
        for e, price in enumerate(prices):
            tiers[price] |= 1 << e
        assert not (I & tiers[K])

        low, high, Z = 0, I, I
        for tier in tiers[:K]:
            # low is a basis of the strictly cheaper elements in M1.
            # high contains the selected elements at this price or above.
            Z |= self.block_greedy(tier & ~I, low | (tier & I), high, False)
            low = self.basis(1, tier, low)
            high &= ~tier

        updated = list(prices)
        J = 0
        for j in reversed(range(K)):
            J = self.basis(2, Z & tiers[j], J)
            # J is the new selected set at old prices >= j.
            for e in bits(tiers[j] & ~J):
                if not self.ask(2, J | (1 << e)):
                    updated[e] += 1
        self.counts["auction_rounds"] += 1
        return J, tuple(updated)

    def approximate(self, K: int):
        I, prices = 0, (0,) * self.n
        for _ in range(2*K*K):
            state = self.bid_round(I, prices, K)
            if state == (I, prices):  # deterministic fixed point
                break
            I, prices = state
        return I

    def graph(self, I: int) -> Graph:
        """Read the two terminal incidences per row and hide all real exchanges."""
        s, t = self.n, self.n + 1
        known = [0] * (self.n + 2)
        for y in bits(self.full ^ I):
            if self.ask(1, I | (1 << y)):
                known[s] |= 1 << y
            if self.ask(2, I | (1 << y)):
                known[y] |= 1 << t

        def test(y: int, group: int, outgoing: bool):
            return self.exchange(I, y, group & I, 2 if outgoing else 1)

        return Graph(self.n+2, I | (1 << s) | (1 << t), test, known)

    def augment_or_cut(self, I: int, rng, c: int, *, certificate=False):
        """Return (path, None) on success, or (None, W) for an optimal I."""
        self.stage = "certificate" if certificate else "finish"
        g = self.graph(I)
        s, t = self.n, self.n + 1
        L = (g.N-1).bit_length()
        if certificate and cube_ceiling(I.bit_count()+1) <= L:
            reached, learned = read_all(g, s)
            self.counts["certificate_scans"] += 1
        else:
            m = g.columns.bit_count()
            k = cube_ceiling(m+1)-1
            plan = Plan(64*k, (k, m), (k*k, m), 80*g.N*k)
            reached, learned = shortcut_search(g, s, rng, plan, 8*(c+1+8)*L)
        for name, value in vars(g.stats).items():
            self.counts["graph_" + name] += value
        if not (reached >> t & 1):
            return None, reached & self.full
        path = path_in(learned, s, t)
        assert path is not None
        return self.unchord(I, path, g.known), None

    def solve(self, seed=None, *, c=2) -> Solution:
        """The exponent c controls only the query tail. Correctness is unconditional."""
        if not isinstance(c, int) or c < 0:
            raise ValueError("c must be a nonnegative integer")
        rng = random.SystemRandom() if seed is None else random.Random(seed)
        g = self.block_greedy(self.full, 0, 0, False).bit_count()
        K = cube_ceiling(g+1)  # 1 + floor(cube root of g)
        L = (self.n+1).bit_length()
        H = K*K*L + 2
        I = self.approximate(K)
        self.counts.update(greedy_size=g, K=K, H=H, auction_size=I.bit_count())

        lower = [0] * (self.n + 2)
        while True:
            path, lower = self.truncated(I, lower, 2*H)
            if path is None:
                # An early certificate costs at most n+2 extra queries.
                W = mask(x for x in range(self.n) if lower[x] < 2*H)
                if certify(self.n, lambda A: self.ask(1, A), lambda A: self.ask(2, A), I, W):
                    self.counts["cut_after_short"] += 1
                    return Solution(I, W, self.counts)
                break
            I ^= mask(path[1:-1])
            self.counts["short_augments"] += 1

        for _ in range(min(self.n, 2*K//L)):
            path, W = self.augment_or_cut(I, rng, c)
            if path is None:
                return Solution(I, W, self.counts)
            I ^= mask(path[1:-1])
            self.counts["long_augments"] += 1

        path, W = self.augment_or_cut(I, rng, c, certificate=True)
        assert path is None and W is not None
        return Solution(I, W, self.counts)


def solve(n: int, first: Oracle, second: Oracle, seed=None, *, c=2) -> Solution:
    """Solve a pair of matroids on {0,...,n-1}. No ranks are needed."""
    return Sequential(n, first, second).solve(seed, c=c)
