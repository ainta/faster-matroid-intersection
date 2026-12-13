"""Exact maximum-cardinality matroid intersection with two independence oracles.

The public solve() takes n and two predicates on n-bit nonnegative integers.
Its result contains S, W and stage statistics. No query returns a rank.
Use the default seed=None for fresh random bits, or fix a seed to replay a test.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from typing import Callable
import random

from shortcuts import Graph, Plan, bits, find_one, mask, path_in, reached_from

Oracle = Callable[[int], bool]


@dataclass
class Solution:
    selected: int
    cut: int
    counts: Counter


class Instance:
    def __init__(self, n: int, independent1: Oracle, independent2: Oracle):
        self.n = n
        self.full = (1 << n) - 1
        self._oracles = independent1, independent2
        self.counts = Counter()
        self.stage = "setup"

    def ask(self, which: int, subset: int):
        assert not (subset & ~self.full)
        self.counts["queries"] += 1
        self.counts[self.stage + "_queries"] += 1
        return self._oracles[which - 1](subset)

    def exchange(self, I: int, e: int, group: int, which: int):
        assert not (I >> e & 1) and not (group & ~I)
        return bool(group) and self.ask(which, (I ^ group) | (1 << e))

    def basis(self, which: int, group: int, contract=0) -> int:
        """A basis of the additional group over an independent contraction."""
        I = contract
        assert not (I & group)
        for e in bits(group):
            if self.ask(which, I | (1 << e)):
                I |= 1 << e
        return I

    def prices(self, I: int, pi: dict[int, int], K: int, dual: bool):
        """Compute all prices in M2 or M2* from ordinary M2 queries."""
        prices = dict(pi)
        if not dual:
            order = sorted(pi, key=pi.get)
            prefixes = []
            prefix = 0
            for x in order:
                prefix |= 1 << x
                prefixes.append(prefix)
            for e in bits(self.full ^ I):
                add = I | (1 << e)
                if self.ask(2, add):
                    prices[e] = 1
                    continue
                if not self.ask(2, 1 << e):
                    prices[e] = K + 1  # loop
                    continue
                lo, hi = 0, len(order) - 1
                while lo < hi:
                    mid = (lo + hi) // 2
                    if self.ask(2, add ^ prefixes[mid]):
                        hi = mid
                    else:
                        lo = mid + 1
                prices[e] = pi[order[lo]] + 1
            return prices

        # Extend I to a dual basis by complementing a primal basis of E-I.
        B = self.basis(2, self.full ^ I)
        ext = self.full ^ B
        for e in bits(ext ^ I):
            prices[e] = 1
        pool = B
        for f in sorted(bits(ext), key=lambda e: pi.get(e, 0)):
            while pool:
                x = find_one(pool, lambda group: self.exchange(B, f, group, 2))
                if x < 0:
                    break
                prices[x] = pi.get(f, 0) + 1
                pool ^= 1 << x
        for e in bits(pool):
            prices[e] = K + 1  # loop in the dual
        return prices

    def block_greedy(self, T: int, c1: int, c2: int, dual: bool) -> int:
        """Greedy intersection on two minors, or on their two duals.

        Each local primal minor has an independent contraction c_i and
        ground set T. All probes of a local minor use one original query.
        """
        if not dual:
            chosen = 0
            for x in bits(T):
                more = chosen | (1 << x)
                if self.ask(1, c1 | more) and self.ask(2, c2 | more):
                    chosen = more
            return chosen
        if not T:
            return 0
        if T.bit_count() == 1:
            # In a one-element minor, a dual nonloop is a primal loop.
            return T if not self.ask(1, c1 | T) and not self.ask(2, c2 | T) else 0
        L = mask(list(bits(T))[:T.bit_count() // 2])
        R = T ^ L
        left = self.block_greedy(L, self.basis(1, R, c1),
                                 self.basis(2, R, c2), True)
        right = self.block_greedy(R, self.basis(1, L ^ left, c1),
                                  self.basis(2, L ^ left, c2), True)
        return left | right

    def auction(self, K: int, rounds=None, audit=None, dual=False):
        """Return a near-optimum for the requested orientation."""
        self.stage = "auction"
        I, pi = 0, {}
        for _ in range(2 * K * K if rounds is None else rounds):
            self.counts["rounds"] += 1
            old = I
            prices = self.prices(I, pi, K, dual)
            eq = [0] * (K+2)
            for e, j in prices.items():
                eq[j] |= 1 << e
            # Primal uses lower prefixes in M1 and upper prefixes in M2.
            # Dual switches these because restriction dualizes to contraction.
            c = {}
            for which in (1, 2):
                acc = 0
                ascending = (which == 1) != dual
                levels = range(1, K+2) if ascending else range(K+1, 0, -1)
                for j in levels:
                    c[which, j] = acc
                    acc = self.basis(which, eq[j], acc)

            Z = 0
            layers = Counter()
            for j in range(1, K+1):
                fixed = I & eq[j]
                block = eq[j] ^ fixed
                c1, c2 = c[1, j], c[2, j]
                if not dual:
                    c1 = self.basis(1, fixed, c1)
                    c2 = self.basis(2, fixed, c2)
                chosen = self.block_greedy(block, c1, c2, dual)
                layers[j] = fixed | chosen
                Z |= layers[j]
            if dual:
                # A descending dual basis on Z complements an ascending
                # primal basis of M2/(E-Z) restricted to Z.
                B = self.basis(2, self.full ^ Z)
                for j in range(1, K+1):
                    B = self.basis(2, layers[j], B)
                I = Z & ~B
            else:
                I = 0
                for j in range(K, 0, -1):
                    I = self.basis(2, layers[j], I)
            pi = {e: prices[e] for e in bits(I)}
            self.counts["price_swaps"] += (Z ^ I).bit_count()
            self.counts["proposals"] += (Z ^ old).bit_count()
            if audit is not None:
                audit(old, prices, layers, I, pi)
            if Z == old:
                break  # Fixed point. More rounds would make no change.
        return I

    def truncated(self, I: int, lower: list[int], limit: int):
        """One capped BFS. Return (path or None, clipped labels)."""
        self.stage = "short"
        s, t = self.n, self.n + 1
        dist = [limit] * (self.n + 2)
        dist[s] = 0
        parent = {}
        frontier = 1 << s
        avail_rows, avail_cols = self.full ^ I, I
        for d in range(1, limit + 1):
            if not frontier:
                break
            nxt = 0
            if d % 2:
                for e in bits(avail_rows):
                    if lower[e] > d:
                        continue
                    if d == 1:
                        if not self.ask(1, I | (1 << e)):
                            continue
                        a = s
                    else:
                        a = find_one(frontier, lambda group: self.exchange(I, e, group, 1))
                        if a < 0:
                            continue
                    avail_rows ^= 1 << e
                    dist[e], parent[e] = d, a
                    nxt |= 1 << e
            else:
                for e in bits(frontier):
                    if self.ask(2, I | (1 << e)):
                        parent[t] = e
                        path = [t]
                        while path[-1] != s:
                            path.append(parent[path[-1]])
                        return path[::-1], [min(x, d) for x in dist]
                    while avail_cols:
                        a = find_one(avail_cols, lambda group: self.exchange(I, e, group, 2))
                        if a < 0:
                            break
                        avail_cols ^= 1 << a
                        dist[a], parent[a] = d, e
                        nxt |= 1 << a
            frontier = nxt
        return None, dist

    def exchange_graph(self, I: int):
        s, t = self.n, self.n + 1
        cols = I | (1 << s) | (1 << t)
        known = [0] * (self.n + 2)
        for e in bits(self.full ^ I):
            if self.ask(1, I | (1 << e)):
                known[s] |= 1 << e
            if self.ask(2, I | (1 << e)):
                known[e] |= 1 << t

        def test(y: int, group: int, outgoing: bool):
            return self.exchange(I, y, group & I, 2 if outgoing else 1)

        # Terminal rows need only one witness per reachable column.
        first = known[s]
        last = mask(e for e in bits(self.full ^ I) if known[e] >> t & 1)
        if not (first & last):
            for endpoints, which in ((first, 2), (last, 1)):
                pool = I
                for e in bits(endpoints):
                    while pool:
                        a = find_one(pool, lambda group: self.exchange(I, e, group, which))
                        if a < 0:
                            break
                        pool ^= 1 << a
                        tail, head = (e, a) if which == 2 else (a, e)
                        known[tail] |= 1 << head
        rows = self.full & ~(I | first | last)
        return Graph(self.n + 2, cols, test, known, rows=rows)

    def unchord(self, I: int, path: list[int], known: list[int]):
        s, t = self.n, self.n + 1
        # Iterate over the original rows. A later deletion cannot create a chord.
        for e in path[1:-1:2]:
            if e not in path:
                continue
            while True:
                j = path.index(e)
                before = mask(path[:j-1:2])
                after = mask(path[j+3::2])
                if before >> s & 1 and known[s] >> e & 1:
                    a = s
                else:
                    a = find_one(before & I, lambda group: self.exchange(I, e, group, 1))
                if a >= 0:
                    path = path[:path.index(a)+1] + path[j:]
                    self.counts["shortenings"] += 1
                    continue
                if after >> t & 1 and known[e] >> t & 1:
                    a = t
                else:
                    a = find_one(after & I, lambda group: self.exchange(I, e, group, 2))
                if a >= 0:
                    path = path[:j+1] + path[path.index(a):]
                    self.counts["shortenings"] += 1
                    continue
                break
        return path

    def finish_one(self, I: int, rng, plan: Plan | None = None):
        self.stage = "finish"
        graph = self.exchange_graph(I)
        s, t = self.n, self.n + 1
        for e in bits(graph.known[s]):
            if graph.known[e] >> t & 1:
                return [s, e, t], None
        F, learned = reached_from(graph, s, rng, plan)
        for name, number in vars(graph.stats).items():
            self.counts["graph_" + name] += number
        if F >> t & 1:
            path = path_in(learned, s, t)
            assert path is not None
            path = self.unchord(I, path, graph.known)
            return path, None
        return None, (F & self.full)

    def solve(self, seed=None, *, plan: Plan | None = None,
              auction_rounds=None, H=None):
        """Optional plan/rounds/H overrides are for stress testing only."""
        if self.n == 0:
            self.counts["K"] = 1
            self.counts["cut_after_short"] = 1
            return Solution(0, 0, self.counts)
        rng = random.SystemRandom() if seed is None else random.Random(seed)
        self.stage = "setup"
        d1 = self.basis(1, self.full).bit_count()
        d2 = self.basis(2, self.full).bit_count()
        dual = d1 + d2 > self.n
        self.counts["dual_auction"] = int(dual)
        g = self.block_greedy(self.full, 0, 0, dual).bit_count()
        self.counts["greedy_size"] = g
        K = 2
        while K**3 < g:
            K += 1
        if H is None:
            H = K*K*(self.n+1).bit_length() + 2
        self.counts["K"] = K
        self.counts["H"] = H
        I = self.auction(K, auction_rounds, dual=dual)
        if dual:
            span = self.full ^ I
            I = self.basis(1, span) & self.basis(2, span)
        self.counts["auction_size"] = I.bit_count()
        lower = [0] * (self.n + 2)
        # Every search now uses the original orientation.
        while H:
            path, new_lower = self.truncated(I, lower, 2*H)
            assert all(a <= b for a, b in zip(lower, new_lower))
            lower = new_lower
            if path is None:
                # If the last layer was empty, there is no further frontier.
                # Otherwise try the cut just before the last layer.
                W = mask(x for x in range(self.n) if lower[x] < 2*H)
                if certify(self.n, lambda A: self.ask(1,A), lambda A: self.ask(2,A), I, W):
                    self.counts["cut_after_short"] += 1
                    return Solution(I, W, self.counts)
                break
            I ^= mask(path[1:-1])
            self.counts["short_augments"] += 1
        while True:
            path, W = self.finish_one(I, rng, plan)
            if path is None:
                return Solution(I, W, self.counts)
            I ^= mask(path[1:-1])
            self.counts["long_augments"] += 1


def solve(n: int, independent1: Oracle, independent2: Oracle, seed=None) -> Solution:
    return Instance(n, independent1, independent2).solve(seed)


def certify(n: int, independent1: Oracle, independent2: Oracle, S: int, W: int):
    """Independent O(n) check of the primal solution and the two spanning sets."""
    full = (1 << n) - 1
    if (S | W) & ~full or not independent1(S) or not independent2(S):
        return False
    for side, oracle in ((full ^ W, independent1), (W, independent2)):
        for e in bits(side & ~S):
            if oracle((S & side) | (1 << e)):
                return False
    return True

