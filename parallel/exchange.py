"""Independence-oracle implementation of the sparse finishing algorithm.

Represent subsets of 0,...,n-1 by integer masks. A plan yields a list of
(side, mask) tests BEFORE seeing any reply from that list. drive() is the
only place that calls either input oracle. Source and sink are implicit.
Classification and sampling affect costs, never which answers are correct.
This reference code omits asymptotic budget cutoffs and the rare fallback.
"""
import math
import random
from collections import Counter


def items(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def mask_of(seq):
    z = 0
    for x in seq:
        z |= 1 << x
    return z


def parallel(plans):
    """Run finitely many independent plans concurrently."""
    tasks = list(plans)
    result = [None] * len(tasks)
    active = dict.fromkeys(range(len(tasks)))
    while active:
        batch, waiting = [], []
        for i, answer in active.items():
            while True:
                try:
                    q = tasks[i].send(answer)
                except StopIteration as stop:
                    result[i] = stop.value
                    break
                if q:
                    waiting.append((i, len(batch), len(batch) + len(q)))
                    batch.extend(q)
                    break
                answer = []
        if not batch:
            break
        replies = yield batch
        active = {i: replies[a:b] for i, a, b in waiting}
    return result


def drive(plan, oracles, stats):
    """Evaluate each complete batch independently of the order of its tests."""
    answer = None
    while True:
        try:
            q = plan.send(answer)
        except StopIteration as stop:
            return stop.value
        if q:
            stats['rounds'] += 1
            stats['queries'] += len(q)
            stats['max_width'] = max(stats['max_width'], len(q))
        answer = [oracles[i](mask) for i, mask in q]


class Exchange:
    def __init__(self, n, S, rng, stats):
        self.n, self.S, self.rng, self.stats = n, S, rng, stats
        self.E = (1 << n) - 1
        self.out = self.E ^ S

    def neighbors(self):
        y = list(items(self.out))
        a = yield [(side, self.S | (1 << e)) for side in (0, 1) for e in y]
        return tuple(mask_of(e for e, ok in zip(y, a[j*len(y):(j+1)*len(y)]) if ok)
                     for j in (0, 1))

    def row(self, side, y, X, h):
        """At most h adjacent inside vertices of outside vertex y, in X."""
        assert not (X & self.out) and self.out >> y & 1
        if h == 0 or not X:
            return []
        cols = list(items(X))
        blocks = [cols]
        while blocks:
            q = [(side, (self.S & ~mask_of(b)) | (1 << y)) for b in blocks]
            ans = yield q
            hits = [b for b, ok in zip(blocks, ans) if ok][:h]
            if all(len(b) == 1 for b in hits):
                return [b[0] for b in hits]
            blocks = []
            for b in hits:
                if len(b) == 1:
                    blocks.append(b)
                else:
                    k = len(b) // 2
                    blocks.extend([b[:k], b[k:]])
        return []

    def columns(self, side, Y, X, h):
        """At most h incident outside rows in Y for each inside column in X."""
        assert h >= 1
        ret = {x: [] for x in items(X)}
        rows = list(items(Y))
        self.rng.shuffle(rows)
        k, start = 1, 0
        while start < len(rows) and X:
            group = rows[start:start+k]
            inc = yield from parallel(self.row(side, y, X, self.n) for y in group)
            for y, cols in zip(group, inc):
                for x in cols:
                    if len(ret[x]) < h:
                        ret[x].append(y)
                        if len(ret[x]) == h:
                            X &= ~(1 << x)
            k *= 2
            start += len(group)
        return ret

    def incoming(self, tails, heads, h, reverse=False):
        """List incoming arcs across a pair of adjacent layers."""
        if not heads or not tails:
            return {v: [] for v in items(heads)}
        if heads & self.out:
            assert not (heads & self.S or tails & self.out)
            side = int(reverse)
            rows = list(items(heads))
            ans = yield from parallel(self.row(side, y, tails, h) for y in rows)
            return dict(zip(rows, ans))
        assert not (tails & self.S)
        return (yield from self.columns(int(not reverse), tails, heads, h))

    def store_light(self, new, U, reverse):
        """List all arcs from newly light tails into U using both orientations."""
        new_y = list(items(new & self.out))
        all_y = list(items(U & self.out))
        masks = [(int(not reverse), y, U & self.S) for y in new_y]
        masks += [(int(reverse), y, new & self.S) for y in all_y]
        ans = yield from parallel(self.row(i, y, X, self.n) for i, y, X in masks)
        adj = {x: 0 for x in items(new)}
        for y, cols in zip(new_y, ans[:len(new_y)]):
            adj[y] = mask_of(cols)
        for y, cols in zip(all_y, ans[len(new_y):]):
            for x in cols:
                adj[x] |= 1 << y
        return adj

    def classify(self, pending, U, R, reverse):
        """Sample targets to label tails by their remaining outdegree."""
        k = math.ceil(40 * (self.n / R) * math.log(2*self.n))
        if k >= self.n:
            targets, k = list(range(self.n)), self.n
        else:
            targets = [self.rng.randrange(self.n) for _ in range(k)]
        q, ids = [], []
        for x in items(pending):
            side = int(bool((self.out >> x) & 1) != reverse)
            for y in targets:
                if not (U >> y & 1) or (self.S >> x & 1) == (self.S >> y & 1):
                    continue
                q.append((side, self.S ^ (1 << x) ^ (1 << y)))
                ids.append(x)
        counts = Counter(x for x, hit in zip(ids, (yield q)) if hit)
        return mask_of(x for x in items(pending) if 8*counts[x]*self.n >= 5*k*R)

    def bfs(self, start, R, reverse=False):
        """All element distances, plus one predecessor for every discovered vertex."""
        self.stats['full_searches'] += 1
        front, U, level = start, self.E & ~start, 1
        dist = {x: 1 for x in items(start)}
        pred = {x: None for x in items(start)}
        adj, light = {}, 0
        while front and U:
            self.stats['bfs_batches'] += 1
            pending = (front | U) & ~light
            heavy = yield from self.classify(pending, U, R, reverse)
            new = pending & ~heavy
            adj.update((yield from self.store_light(new, U, reverse)))
            light |= new
            while front and U:
                heavy_step = bool(front & heavy)
                if heavy_step:
                    self.stats['heavy_frontiers'] += 1
                    targets = U & (self.S if front & self.out else self.out)
                    inc = yield from self.incoming(front, targets, 1, reverse)
                    nxt = mask_of(y for y, nb in inc.items() if nb)
                    for y in items(nxt):
                        pred[y] = inc[y][0]
                else:
                    nxt = 0
                    for x in items(front):
                        seen = adj[x] & U & ~nxt
                        for y in items(seen):
                            pred[y] = x
                        nxt |= seen
                U &= ~nxt
                level += 1
                for y in items(nxt):
                    dist[y] = level
                front = nxt
                if heavy_step:
                    break
        return dist, pred

    def layer_search(self, V, start, end, h):
        """Find one shortest path or certify absence in the remaining phase.

        The internal layers V are updated in place. Only one adjacent list
        needs to be refreshed after a certified deletion.
        """
        arcs = yield from parallel(self.incoming(a, b, h) for a, b in zip(V, V[1:]))
        last = -1
        while True:
            reach = V[0] & start
            pred = {x: None for x in items(reach)}
            bad = 0 if (V[0] & ~reach).bit_count() >= h else None
            bad_mask = V[0] & ~reach
            for j, inc in enumerate(arcs, 1):
                nxt = 0
                for y in items(V[j]):
                    for x in inc[y]:
                        if reach >> x & 1:
                            pred[y] = x
                            nxt |= 1 << y
                            break
                reach = nxt
                missing = V[j] & ~reach
                if bad is None and missing.bit_count() >= h:
                    bad, bad_mask = j, missing
            if reach & end:
                return path(pred, next(items(reach & end)))
            if bad is None:
                return []
            assert last < bad
            last = bad
            V[bad] &= ~bad_mask
            self.stats['deletion_steps'] += 1
            self.stats['discarded'] += bad_mask.bit_count()
            if bad < len(V)-1:
                arcs[bad] = yield from self.incoming(V[bad], V[bad+1], h)
                self.stats['pair_refreshes'] += 1


def path(pred, x):
    ans = []
    while x is not None:
        ans.append(x)
        x = pred[x]
    ans.reverse()
    return ans


def finish(n, S, rng, stats, *, cutoff=None, threshold=None, R=None, audit=None):
    """Oracle plan returning a maximum common independent set.
    S is a feasible starting set.
    The optional audit observes states for testing without supplying answers.
    """
    if not n:
        return 0
    cutoff = math.isqrt(n) if cutoff is None else cutoff
    R = math.ceil(n ** 0.75) if R is None else R
    assert R >= 1
    oldD = 0
    while True:
        g = Exchange(n, S, rng, stats)
        start, end = yield from g.neighbors()
        (ds, pred), (dt, _) = yield from parallel([g.bfs(start, R), g.bfs(end, R, True)])
        cand = [(ds[y] + 1, y) for y in items(end) if y in ds]
        if audit:
            audit(S, ds, dt, None, None)
        if not cand:
            return S
        D, last = min(cand)
        assert D >= oldD
        oldD = D
        if D > cutoff:
            P = path(pred, last)
            if audit:
                audit(S, None, None, D, P)
            S ^= mask_of(P)
            stats['long_paths'] += 1
            continue
        stats['phases'] += 1
        V = [mask_of(x for x, d in ds.items() if d == j and dt.get(x) == D-j)
             for j in range(1, D)]
        h = math.ceil(n ** 0.25 * D) if threshold is None else threshold
        assert h >= 1
        while True:
            P = yield from g.layer_search(V, start, end, h)
            if audit:
                audit(S, None, None, D, P)
            if not P:
                break
            assert len(P) == len(V)
            S ^= mask_of(P)
            stats['short_paths'] += 1
            for j, x in enumerate(P):
                V[j] &= ~(1 << x)
            g = Exchange(n, S, rng, stats)
            start, end = yield from g.neighbors()


def complete(n, initial, independence_one, independence_two, seed=2026, **kwargs):
    """Run the reference implementation, returning (maximum_set_mask, counts)."""
    stats = Counter()
    plan = finish(n, initial, random.Random(seed), stats, **kwargs)
    return drive(plan, (independence_one, independence_two), stats), stats
