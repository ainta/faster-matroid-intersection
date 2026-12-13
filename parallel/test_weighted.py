"""Check price rounding, all optimality certificates and the final answer."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import floor
import random
import sys

import prices
from test_smoothing import all_ranks
import weighted as wt


if not __debug__:
    raise RuntimeError('Enable assertions.')


def check_rounding(rng, stats):
    n = rng.randint(1,11)
    h = 1 << rng.randrange(7)
    L = rng.choice((0, 1, 2, 3, 5))
    alpha = Fraction(L, h)
    u = [Fraction(rng.randrange(16),16) for _ in range(n)]
    p = [Fraction(rng.randrange(-99,100),16) for _ in range(n)]
    base = [[rng.randrange(-3,4) for _ in range(n)] for _ in range(2)]
    rounded, cost, k = wt.snap(base,u,p,h,alpha)
    t = Fraction(2*k+1, 2*h)
    f = prices.random_indep(n)
    for s in range(2):
        c = [v + (p[i] if s else u[i]-p[i]) for i,v in enumerate(base[s])]
        y = [v + (1-t if s else t) for v in c]
        assert [floor(z) for z in y] == rounded[s]
        changes = [min(z-floor(z),floor(z)+1-z) <= alpha for z in y]
        cost -= sum(changes)
        jitter = [Fraction(rng.randint(-L,L),h) for _ in y]
        seq = sorted(range(n), key=lambda i: -c[i]-jitter[i])
        new = sorted(seq, key=lambda i: -rounded[s][i])
        assert [i for i in seq if not changes[i]] == [i for i in new if not changes[i]]
        def greedy(xs):
            B = 0
            for i in xs:
                Y = B | (1<<i)
                if f(Y):
                    B = Y
            return B
        A, B = greedy(seq), greedy(new)
        assert (A ^ B).bit_count() <= 2*sum(changes)
        stats['moved'] += A != B
        stats['order_checks'] += 1
    assert cost == 0


def check_instance(w, f, g, rng, counts, independence, **opts):
    r = len(w)
    n = 2*r
    real = (1<<r)-1
    ranks = [all_ranks(r, z) for z in (f,g)]
    def independent(s,x):
        t = x & real
        return x.bit_count() <= r and ranks[s][t] == t.bit_count()
    def evaluate(x, a):
        return sum(a[i] for i in wt.items(x))
    opt = max(evaluate(z,w) for z in range(1<<r) if f(z) and g(z))
    bases = [[wt.mask_of(t) for t in combinations(range(n),r)
              if independent(s,wt.mask_of(t))] for s in (0,1)]
    def audit(A, B, a, b):
        for s, (z,c) in enumerate(((A,a),(B,b))):
            assert independent(s,z) and z.bit_count() == r
            assert evaluate(z,c) == max(evaluate(Y,c) for Y in bases[s])
            counts['price_certificates'] += 1
    def check_greedy(s, seq, cap, B, old):
        assert cap == r
        Q = 0
        for i in seq:
            if independent(s,Q | (1<<i)):
                Q |= 1<<i
        assert Q == B
        counts['greedy_certificates'] += 1
    settings = dict(seed=rng.getrandbits(64), audit=audit, greedy_audit=check_greedy, **opts)
    Z, info = wt.solve_rank(w, ranks[0].__getitem__,ranks[1].__getitem__, **settings)
    assert f(Z) and g(Z) and evaluate(Z,w) == opt
    counts['rank_cases'] += 1
    for k in ('scales','deficit','paths','long_paths','trials'):
        counts[k] += info[k]
    counts['max_hops'] = max(counts['max_hops'], info['max_hops'])
    if independence:
        Y, other = wt.solve(w,f,g, **settings)
        assert Y == Z
        for k in ('scales','deficit','paths','long_paths','max_hops'):
            assert info[k] == other[k]
        counts['independence_cases'] += 1


def run(trials):
    rng = random.Random(2453511)
    counts = Counter()
    for _ in range(trials):
        check_rounding(rng, counts)
    free = lambda x: True
    for w in ([], [-12,0], [4], [2,-3,5,0]):
        check_instance(w, free, free, rng, counts, True, h=1, samples=1, steps=1)
    for k in range(trials):
        n = rng.randint(1,6)
        w = [rng.randrange(-6,22) for _ in range(n)]
        f, g = prices.random_indep(n), prices.random_indep(n)
        check_instance(w, f, g, rng, counts, k%6 == 0,
                       h=rng.choice((1,2,4)),steps=rng.randint(1,3),
                       samples=rng.randint(1,4),trials=1+int(k%20==0))
    for s in (0,150,1040):
        # The last instance has integer offsets exceeding float range
        # and a one-unit difference between optimal perfect matchings.
        w = [(1<<s)+2, (1<<s)+1, (1<<s)+2, 1<<s]
        a = lambda x: (x & 3) != 3 and (x & 12) != 12
        b = lambda x: (x & 5) != 5 and (x & 10) != 10
        check_instance(w, a, b, rng, counts, s<=150, h=1, steps=1, samples=1)
    if trials >= 1000:
        assert counts['long_paths'] and counts['moved']
    print('PASS', dict(sorted(counts.items())))


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 1000)

