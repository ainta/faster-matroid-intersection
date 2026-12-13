"""Asymmetric OR reachability. Vertices are integers and sets are bit masks.

Only an OR predicate on one row and a subset of columns is required. Extra
known arcs can have either type of endpoint. Standard-library Python 3.10+.
The query theorem uses Plan.theorem(). Smaller plans are for stress tests.
"""
from __future__ import annotations

from dataclasses import dataclass
from collections import defaultdict
from typing import Callable
import random

Predicate = Callable[[int], bool]
# outgoing=True asks about arcs from row y to columns U, otherwise from U to y.
RowQuery = Callable[[int, int, bool], bool]


def bits(s: int):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def mask(xs) -> int:
    result = 0
    for x in xs:
        result |= 1 << x
    return result


def find_one(s: int, hits: Predicate) -> int:
    """Return a witness or -1. 'hits' is OR over s."""
    if not s or not hits(s):
        return -1
    # Bisect vertex identifiers. At most ceil(log2 N) further calls.
    lo, hi = 0, s.bit_length()
    while s & (s - 1):
        mid = (lo + hi) // 2
        left = s & ((1 << mid) - 1)
        if left and (left == s or hits(left)):
            s, hi = left, mid
        else:
            s ^= left
            lo = mid
    return s.bit_length() - 1


def transpose(adj: list[int]) -> list[int]:
    result = [0] * len(adj)
    for v, ns in enumerate(adj):
        for u in bits(ns):
            result[u] |= 1 << v
    return result


def closure(adj: list[int]) -> list[int]:
    """Reflexive transitive closure on known arcs. No oracle access."""
    reach = [ns | (1 << v) for v, ns in enumerate(adj)]
    for v in range(len(adj)):
        b = 1 << v
        for u in range(len(adj)):
            if reach[u] & b:
                reach[u] |= reach[v]
    return reach


def path_in(adj: list[int], start: int, target: int) -> list[int] | None:
    parent = {start: None}
    queue = [start]
    seen = 1 << start
    for v in queue:
        if v == target:
            path = []
            while v is not None:
                path.append(v)
                v = parent[v]
            return path[::-1]
        for u in bits(adj[v] & ~seen):
            seen |= 1 << u
            parent[u] = v
            queue.append(u)
    return None


class StopTrial(Exception):
    pass


@dataclass
class Stats:
    calls: int = 0
    trials: int = 0
    aborted: int = 0
    visits: int = 0
    expanded_visits: int = 0
    first_pivots: int = 0
    second_pivots: int = 0
    final_classes: int = 0
    leaf_arcs: int = 0
    cut_rejects: int = 0


class Graph:
    """Representation of the OR interface, without any adjacency back door."""

    def __init__(self, N: int, columns: int, ask: RowQuery, known=None, rows=None):
        self.N = N
        self.all = (1 << N) - 1
        self.columns = columns
        self.rows = (self.all ^ columns) if rows is None else rows
        assert not (self.rows & columns) and not (self.rows & ~self.all)
        self.known = list(known) if known is not None else [0] * N
        assert len(self.known) == N and not (columns & ~self.all)
        self._ask = ask
        self.stats = Stats()
        self.cap = None

    def test(self, y: int, group: int, outgoing: bool) -> bool:
        if not group:
            return False
        assert self.rows >> y & 1 and not (group & ~self.columns)
        self.stats.calls += 1
        return self._ask(y, group, outgoing)

    def charge(self, count):
        """Register visits and enforce the per-trial limit on visits plus listed arcs."""
        self.stats.visits += count
        if self.cap is not None and self.stats.visits + self.stats.leaf_arcs > self.cap:
            raise StopTrial

    def verify(self, reached: int) -> bool:
        """Check the absence of all arcs leaving reached."""
        if any(self.known[i] & ~reached for i in bits(reached)):
            return False
        for y in bits(self.rows):
            out = bool(reached >> y & 1)
            group = self.columns & (~reached if out else reached)
            if self.test(y, group, out):
                return False
        return True


def frontier_groups(rows, column_frontiers, domains, seen, new):
    """Group rows that ask the same first question on a layer.

    Each part stores a row mask, the pivots still allowed to reach those
    rows, and the union of those pivots' frontiers. Splits use only local
    masks. This avoids inspecting every pivot separately at every row.
    """
    parts = [(rows, 0, 0)] if rows else []
    for z, front in column_frontiers.items():
        eligible = rows & domains[z] & ~(seen[z] | new[z])
        if not eligible:
            continue
        refined = []
        bit = 1 << z
        for group, pivots, union in parts:
            yes = group & eligible
            if yes != group:
                refined.append((group ^ yes, pivots, union))
            if yes:
                refined.append((yes, pivots | bit, union | front))
        parts = refined
    first = {}
    for group, pivots, union in parts:
        if pivots:
            first.update(dict.fromkeys(bits(group), (pivots, union)))
    return first


def search(g: Graph, U: int, pivots: int, R: int, reverse: bool,
           explicit: list[int], learned: list[int],
           domains: dict[int, int] | None = None) -> dict[int, dict[int, int]]:
    """Batched bounded BFS. Transpose explicit arcs in advance for reverse.

    'explicit' is read only. 'learned' accumulates true original arcs and is
    never read for deciding which queries to make. Each pivot z can use a
    different induced graph on domains[z] within the common vertex set U.
    """
    rows, columns = U & g.rows, U & g.columns
    cur = {z: 1 << z for z in bits(pivots)}
    if domains is None:
        domains = {z: U for z in cur}
    assert all((domains[z] >> z & 1) and not (domains[z] & ~U) for z in cur)
    seen = cur.copy()
    dist = {z: {z: 0} for z in cur}
    g.charge(pivots.bit_count())
    for step in range(1, min(R, g.N - 1) + 1):
        if not cur:
            break
        nxt = {z: 0 for z in cur}
        for z, f in cur.items():
            # The explicit part may contain same-side arcs.
            for v in bits(f):
                fresh = explicit[v] & domains[z] & ~(seen[z] | nxt[z])
                g.charge(fresh.bit_count())
                nxt[z] |= fresh
            # Rows on this pivot frontier can list fresh columns directly.
            for y in bits(f & rows):
                while True:
                    pool = domains[z] & columns & ~(seen[z] | nxt[z])
                    x = find_one(pool, lambda group: g.test(y, group, not reverse))
                    if x < 0:
                        break
                    a, b = (x, y) if reverse else (y, x)
                    learned[a] |= 1 << b
                    g.charge(1)
                    nxt[z] |= 1 << x

        col_front = {z: f & columns for z, f in cur.items() if f & columns}
        if col_front:
            first = frontier_groups(rows, col_front, domains, seen, nxt)
            for y in sorted(first):
                original, initial_union = first[y]
                ids = original

                def hits(group: int) -> bool:
                    if group == original:
                        return g.test(y, initial_union, reverse)
                    union = 0
                    for a in bits(group):
                        union |= col_front[a]
                    return g.test(y, union, reverse)

                # Exclude pivot identifiers, since frontiers may overlap.
                while ids:
                    z = find_one(ids, hits)
                    if z < 0:
                        break
                    ids ^= 1 << z
                    x = find_one(col_front[z], lambda group: g.test(y, group, reverse))
                    assert x >= 0
                    a, b = (y, x) if reverse else (x, y)
                    learned[a] |= 1 << b
                    g.charge(1)
                    nxt[z] |= 1 << y
        cur = {z: f for z, f in nxt.items() if f}
        for z, f in cur.items():
            seen[z] |= f
            for v in bits(f):
                dist[z][v] = step
    return dist


def cube_ceiling(a: int) -> int:
    lo = 0
    hi = 1 << ((a.bit_length() + 2)//3)
    while lo < hi:
        mid = (lo+hi)//2
        if mid**3 >= a:
            hi = mid
        else:
            lo = mid+1
    return lo


@dataclass(frozen=True)
class Plan:
    B: int
    first: tuple[int, int]   # numerator, denominator
    second: tuple[int, int]
    visit_cap: int

    @staticmethod
    def theorem(N: int, m: int, a: int):
        assert N >= m >= 1 and 0 <= a <= N-m
        mu = max(1, min(m, a))
        k = cube_ceiling(mu+1)-1
        assert k**3 <= mu < (k+1)**3
        return Plan(64*k, (k, m), (k*k, m), 80*N*k)


def sampled(pool: int, probability: tuple[int, int], rng: random.Random) -> int:
    num, den = probability
    assert 0 <= num <= den and den > 0
    return mask(z for z in bits(pool) if rng.randrange(den) < num)


def signatures(N: int, fwd, rev, threshold: int, restrict=None):
    """Bit z records z -> v. Bit N+z records v -> z."""
    signature = [0] * N
    for i, search_results in enumerate((fwd, rev)):
        for z, distances in search_results.items():
            code = 1 << (i*N+z)
            domain = -1 if restrict is None else restrict[z]
            for v, d in distances.items():
                if d <= threshold and (domain >> v & 1):
                    signature[v] |= code
    return signature


def classes(U: int, signature: list[int]):
    """Partition vertices by exact signature, omitting any double hit."""
    N = len(signature)
    cells = defaultdict(int)
    for v in bits(U):
        code = signature[v]
        if not (code & (code >> N)):
            cells[code] |= 1 << v
    return dict(cells)


def expand(code: int, must: list[int], may: list[int]) -> int:
    """The vertices where this code is allowed in the enlarged search."""
    return mask(v for v in range(len(must))
                if not (must[v] & ~code or code & ~may[v]))


def learn_internal(g: Graph, U: int, learned: list[int]):
    """List all previously hidden incidences inside the final class."""
    for y in bits(U & g.rows):
        for out in (True, False):
            pool = U & g.columns
            while pool:
                x = find_one(pool, lambda group: g.test(y, group, out))
                if x < 0:
                    break
                pool ^= 1 << x
                a, b = (y, x) if out else (x, y)
                learned[a] |= 1 << b
                g.stats.leaf_arcs += 1
                g.charge(0)


def trial(g: Graph, plan: Plan, rng: random.Random, adj, back) -> list[int] | None:
    """Two sampling rounds, with all oracle searches on the same frozen graph.

    The output contains only genuine base arcs. Its closure together with the
    earlier learned arcs includes every shortcut used in the proof.
    """
    learned = [0] * g.N
    g.stats.trials += 1
    g.cap = g.stats.visits + g.stats.leaf_arcs + plan.visit_cap
    N, B = g.N, plan.B
    try:
        Z = sampled(g.columns, plan.first, rng)
        g.stats.first_pivots += Z.bit_count()
        f = search(g, g.all, Z, 5*B, False, adj, learned)
        r = search(g, g.all, Z, 5*B, True, back, learned)
        T = rng.randrange(3*B, 4*B)
        exact = signatures(N, f, r, T)
        groups = classes(g.all, exact)
        must, may = signatures(N, f, r, T-B), signatures(N, f, r, T+B)
        first_valid = 0
        for U in groups.values():
            first_valid |= U

        W = sampled(first_valid & g.columns, plan.second, rng)
        g.stats.second_pivots += W.bit_count()
        core = {z: groups[exact[z]] for z in bits(W)}
        enlarged = {code: expand(code, must, may)
                    for code, U in groups.items() if U & W}
        domains = {z: enlarged[exact[z]] for z in bits(W)}
        assert all(not (core[z] & ~domains[z]) for z in core)
        f = search(g, g.all, W, 2*B, False, adj, learned, domains)
        r = search(g, g.all, W, 2*B, True, back, learned, domains)
        for results in (f, r):
            g.stats.expanded_visits += sum(
                not (core[z] >> v & 1) for z in results for v in results[z])
        S = rng.randrange(B, 2*B)
        fine = signatures(N, f, r, S, core)
        for U in groups.values():
            for V in classes(U, fine).values():
                g.stats.final_classes += 1
                learn_internal(g, V, learned)
        return learned
    except StopTrial:
        g.stats.aborted += 1
        return None
    finally:
        g.cap = None


def reached_from(g: Graph, s: int, rng: random.Random, plan: Plan | None = None):
    """Return the reachable set and the original arcs witnessing it.

    A trial may abort. Each bounded check still reaches strictly more
    vertices than the previous failed check, since B is at least two.
    """
    plan = plan or Plan.theorem(g.N, g.columns.bit_count(), g.rows.bit_count())
    assert plan.B >= 2
    adj = g.known.copy()
    learned = g.known.copy()
    previous = 0
    for _ in range(g.N):
        out = trial(g, plan, rng, adj, transpose(adj))
        if out is not None:
            for u in range(g.N):
                learned[u] |= out[u]
            adj = closure(learned)
        dist = search(g, g.all, 1 << s, plan.B, False, adj, learned)
        F = mask(dist[s])
        assert previous & ~F == 0 and F != previous
        if g.verify(F):
            return F, learned
        g.stats.cut_rejects += 1
        previous = F
        # Every member of F has a path in learned. Keep a shortcut from s.
        adj[s] |= F
    raise AssertionError("Stopping check failed")
