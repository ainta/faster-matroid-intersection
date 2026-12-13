"""Deterministic parallel matroid intersection with polynomial query width.

This small-instance reference implementation literally constructs a covering
family. The construction can take exponential local time and memory. Queries
are made only by drive, in batches chosen before their replies are seen.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt

from exchange import drive, items, mask_of, parallel
from intersection import ceil_root, greedy_small


def _sets(m, k):
    return [mask_of(a) for a in combinations(range(m), k)]


@lru_cache(maxsize=128)
def cover(m, b, s):
    """Cover s-sets from below with b-sets. No matroid queries."""
    if not 1 <= b <= s <= m:
        raise ValueError('Expected 1 <= b <= s <= m')
    blocks = _sets(m, b)
    if b == s:
        return tuple(blocks)
    if m == s:
        return (blocks[0],)
    targets = _sets(m, s)
    # Bit j in a coverage vector denotes the jth target in this enumeration.
    vectors = [sum(1 << j for j, t in enumerate(targets) if not x & ~t) for x in blocks]
    unseen = (1 << len(targets)) - 1
    chosen = []
    while unseen:
        i = max(range(len(blocks)), key=lambda z: (vectors[z] & unseen).bit_count())
        assert vectors[i] & unseen
        chosen.append(blocks[i])
        unseen &= ~vectors[i]
    assert len(chosen) <= ((m + 1) * comb(m, b) + comb(s, b) - 1) // comb(s, b)
    return tuple(chosen)


def size_limit(n, m, b):
    """Smallest s satisfying (s-b+1)^b * 2n >= (m-b+1)^b."""
    lo, hi = b-1, m
    while hi > lo + 1:
        mid = (lo+hi)//2
        if 2*n*(mid-b+1)**b >= (m-b+1)**b:
            hi = mid
        else:
            lo = mid
    return hi


def basis_plan(n, side, anchor, live, k, stats):
    """Return a basis of the contracted restriction. k bounds residual rank."""
    if not live or k == 0:
        return 0
    k = min(k, live.bit_count())
    b = 1 + isqrt(k - 1)
    chosen = full = shrinks = 0
    while live.bit_count() >= b:
        labels = tuple(items(live))
        m = len(labels)
        s = size_limit(n, m, b)
        blocks = [mask_of(labels[j] for j in items(z)) for z in cover(m, b, s)]
        prefixes = {}
        for x in blocks:
            p = 0
            for e in items(x):
                p |= 1 << e
                prefixes[p] = None
        query = [(side, anchor | chosen | p) for p in prefixes]
        assert len(query) <= 2*n*(m+1)*b
        replies = yield query
        ok = dict(zip(prefixes, replies))
        block = next((x for x in blocks if ok[x]), 0)
        if block:
            chosen |= block
            live &= ~block
            full += 1
            stats['contractions'] += 1
            assert full*b <= k
            continue
        # Once a block ceases to be intact it stays that way. A single
        # pass over the original family therefore suffices.
        for block in blocks:
            if live.bit_count() < s:
                break
            if block & ~live:
                continue
            p = 0
            for e in items(block):
                p |= 1 << e
                if not ok[p]:
                    live ^= 1 << e
                    stats['removed'] += 1
                    break
        assert live.bit_count() < s
        assert 2*n*max(0, live.bit_count()-b+1)**b <= (m-b+1)**b
        stats['reductions'] += 1
        shrinks += 1
        assert shrinks <= b
    return chosen | (yield from greedy_small(side, anchor | chosen, live))


def find_basis(n, k, independent):
    """Find a basis with fixed block size ceil(sqrt(k))."""
    if n < 0 or k < 1:
        raise ValueError('n must be nonnegative and k must be positive')
    stats = Counter()
    plan = basis_plan(n, 0, 0, (1 << n)-1, k, stats)
    return drive(plan, (independent,), stats), stats


def ordered_plan(n, side, order, old, k, stats):
    """Rank all prefixes after contracting their known part of the old basis."""
    prefix = 0
    anchors, calls = [], []
    for x in order:
        prefix |= 1 << x
        anchor = prefix & old
        anchors.append(anchor.bit_count())
        calls.append(basis_plan(n, side, anchor, prefix & ~anchor, k, stats))
    extensions = yield from parallel(calls)
    result = previous = 0
    for x, a, y in zip(order, anchors, extensions):
        rank = a + y.bit_count()
        assert previous <= rank <= previous+1 and y.bit_count() <= k
        if rank > previous:
            result |= 1 << x
        previous = rank
    return result


def finish_plan(n, current, stats):
    """All exchange edges in one batch for each shortest augmentation."""
    s, t = n, n+1
    while True:
        tests = []
        for y in items(((1 << n)-1) & ~current):
            p = current | (1 << y)
            tests.extend([(s, y, 0, p), (y, t, 1, p)])
            for x in items(current):
                q = p ^ (1 << x)
                tests.extend([(x, y, 0, q), (y, x, 1, q)])
        ans = yield [(i, q) for _, _, i, q in tests]
        graph = [[] for _ in range(n+2)]
        for (u, v, _, _), present in zip(tests, ans):
            if present:
                graph[u].append(v)
        pred, queue = {s: s}, deque([s])
        while queue and t not in pred:
            u = queue.popleft()
            for v in graph[u]:
                if v not in pred:
                    pred[v] = u
                    queue.append(v)
        if t not in pred:
            return current
        u = pred[t]
        while u != s:
            current ^= 1 << u
            u = pred[u]
        stats['augmentations'] += 1


def intersection_plan(n, stats, H=None, k=None, audit=None):
    if n == 0:
        return 0
    H = ceil_root(n, 5) if H is None else H
    k = ceil_root(n**4, 5) if k is None else k
    if min(k, H) < 1:
        raise ValueError('k and H must be positive')
    p = [0] * n
    A, B = yield from parallel(ordered_plan(n, i, range(n), 0, n, stats) for i in (0, 1))
    while True:
        if audit is not None:
            audit(A, B, tuple(p))
        D = [e for e in items(A & ~B) if p[e] < 2*H]
        if len(D) < k:
            break
        for e in D[:k]:
            p[e] += 1
        left = sorted(range(n), key=lambda x: p[x]//2)
        right = sorted(range(n), key=lambda x: -((p[x]+1)//2))
        A, B = yield from parallel([ordered_plan(n, 0, left, A, k, stats),
                                    ordered_plan(n, 1, right, B, k, stats)])
        stats['updates'] += 1
        assert stats['updates']*k <= 2*n*H
    stats['after_auction'] = (A & B).bit_count()
    answer = yield from finish_plan(n, A & B, stats)
    assert stats['augmentations'] <= k - 1 + stats['after_auction']//H
    return answer


def solve(n, independent_one, independent_two, **kwargs):
    """Return the maximum-cardinality mask and query statistics."""
    if n < 0:
        raise ValueError('n must be nonnegative')
    stats = Counter()
    algorithm = intersection_plan(n, stats, **kwargs)
    return drive(algorithm, (independent_one, independent_two), stats), stats


if __name__ == '__main__':
    edges = [(0, 0), (0, 1), (1, 0), (2, 1), (2, 2), (3, 2), (3, 3)]

    def oracle(side):
        return lambda z: len({edges[e][side] for e in items(z)}) == z.bit_count()

    Z, info = solve(len(edges), oracle(0), oracle(1), H=3, k=2)
    print('Matching of size', Z.bit_count(), [edges[x] for x in items(Z)])
    print(dict(info))
