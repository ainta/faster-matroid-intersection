"""Stress tests for the finite reference implementation of smoothing."""
from collections import Counter
import random
import sys

import prices
import smoothing as sm

if not __debug__:
    raise RuntimeError('Enable assertions.')


def all_ranks(n, independent):
    ranks = [0]*(1<<n)
    for x in range(1,1<<n):
        if independent(x):
            ranks[x] = x.bit_count()
        else:
            ranks[x] = max(ranks[x^(1<<e)] for e in sm.items(x))
    return ranks


def check_optimizer(n, rng, counts):
    samples = rng.randint(1,7)
    seqs = [rng.sample(range(n), n) for _ in range(samples)]
    bases = [rng.getrandbits(n) for _ in range(samples)]
    cost, pairs, q = sm.fit(n, seqs, bases)

    # Generate every predictor, independently of the cost decomposition.
    def rules(left, chosen, singletons):
        if not left:
            yield chosen, singletons
            return
        i = min(left)
        yield from rules(left-{i}, chosen, singletons)
        yield from rules(left-{i}, chosen, singletons | (1 << i))
        for j in left-{i}:
            yield from rules(left-{i,j}, chosen+[(i,j)], singletons)

    def test(paired, fixed):
        loss = 0
        freq = [0]*n
        for seq, B in zip(seqs, bases):
            v = fixed
            for i,j in paired:
                winner = min((i,j), key=seq.index)
                v |= 1 << winner
            loss += (v^B).bit_count()
            for x in sm.items(v):
                freq[x] += 1
        return loss, tuple(freq)

    involved = {x for pair in pairs for x in pair}
    fixed = sm.mask_of(i for i in range(n) if i not in involved and q[i])
    assert test(pairs, fixed) == (cost, q)
    assert cost == min(test(p,f)[0] for p,f in rules(set(range(n)),[],0))
    counts['fit_checks'] += 1


def run_case(n, f, g, rng, counts, use_io, **opts):
    ranks = [all_ranks(n, z) for z in (f,g)]
    opt = max(x.bit_count() for x in range(1<<n)
              if ranks[0][x] == ranks[1][x] == x.bit_count())
    def audit(s, seq, cap, B, old):
        P = 0
        for j in seq:
            candidate = P | (1<<j)
            if candidate.bit_count() <= cap and (f,g)[s](candidate):
                P = candidate
        assert B == P, (n,s,seq,cap,B,P)
        if old is not None:
            assert old.bit_count() == P.bit_count()
        counts['checked_bases'] += 1

    seed = rng.getrandbits(64)
    Z, stats = sm.solve_rank(n, ranks[0].__getitem__, ranks[1].__getitem__,
                            seed=seed, audit=audit, **opts)
    assert Z.bit_count() == opt and f(Z) and g(Z)
    assert stats['rounded_size'] + stats['augmentations'] == opt
    counts['rank_runs'] += 1
    for k in ('rounded_size','augmentations','rank_loss','trials','stages','pairs'):
        counts[k] += stats[k]
    if use_io:
        Y, info = sm.solve(n, f, g, seed=seed, audit=audit, **opts)
        # Same actual gradient samples. The extra future samples are
        # updated but never allowed to change an earlier decision.
        assert Y == Z
        for k in ('stages','rounded_size','augmentations','rank_loss','pairs','empirical_errors'):
            assert info[k] == stats[k], (k,info[k],stats[k])
        counts['independence_runs'] += 1
        for k in ('updated','unchanged','changed','doublings'):
            counts[k] += info[k]


def run(trials):
    rng = random.Random(7511711)
    counts = Counter()
    for steps in range(1, 1025):
        last = [None]*steps
        updates = [0]*steps
        for t in range(steps):
            for j in range(t, sm.block_end(steps, t, True)):
                assert last[j] == (t-(t & -t) if t else None)
                last[j] = t
                updates[j] += 1
            assert last[t] == t
        assert max(updates) <= steps.bit_length()
        counts['schedules'] += 1
    for j in range(max(30,trials//2)):
        check_optimizer(1+j%6, rng, counts)
    run_case(0, lambda z: True, lambda z: True, rng, counts, True,
             h=1, steps=1, samples=1)
    for j in range(trials):
        n = rng.randint(1,9)
        f,g = prices.random_indep(n), prices.random_indep(n)
        use_io = j%4 == 0
        run_case(n, f, g, rng, counts, use_io, h=rng.choice([1,2,4]),
                 steps=rng.randint(1,4), samples=rng.randint(1,6),
                 trials=1+int(j%11==0))

    # Even cycles and a path supporting a unique perfect matching.
    for k in (2,3,4,5):
        for cycle in (False,True):
            edges = [(i,i) for i in range(k)]
            edges += [(i,(i+1)%k) for i in range(k-1+int(cycle))]
            rng.shuffle(edges)
            def oracle(side):
                return lambda x: len({edges[e][side] for e in sm.items(x)}) == x.bit_count()
            run_case(len(edges), oracle(0), oracle(1), rng, counts, k<=3,
                     h=4, steps=5, samples=8)
    # A large move between two bases deliberately forces a restart in
    # the rank-bounded prefix merge.
    n = 10
    old = (1<<5)-1
    g = lambda mask: mask.bit_count() <= 5
    attempt = sm.Greedy(n, False, counts, 911, None)
    z = sm._driver(attempt.get(0, tuple(reversed(range(n))),5,old), (g,g), counts)
    assert z == old<<5 and counts['doublings'] >= 3
    # With one element of each pair introduced at a time, half the ground
    # set changes but the largest prefix deficit is one.
    prefer = tuple(i for j in range(5) for i in (j+5,j))
    def paired(x):
        return not (x & (x >> 5))
    before = counts['doublings']
    z = sm._driver(attempt.get(0, prefer,5,old), (paired,paired), counts)
    assert z == old<<5 and counts['doublings'] == before
    # Compare all three sampling schedules on a longer stage.
    for steps in (7, 8, 9, 19, 32):
        opts = dict(steps=steps, seed=315, h=2, samples=4)
        runs = [sm.solve(6, lambda x: x.bit_count() <= 3,
                         lambda x: not (x & (x >> 3)), prepare=mode, **opts)
                for mode in (False, True, 'all')]
        for B, stat in runs:
            assert B == runs[0][0] and B.bit_count() == 3
            for key in ('empirical_errors','pairs','rank_loss','rounded_size'):
                assert stat[key] == runs[0][1][key]
        assert 0 < runs[1][1]['updated'] < runs[2][1]['updated']
        counts['schedule_comparisons'] += 1
    assert counts['updated'] and counts['changed'] and counts['unchanged']
    assert counts['pairs']
    print('PASS', dict(counts))


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 100)

