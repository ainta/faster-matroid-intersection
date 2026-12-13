"""Check both sides of the short-path cutoff with primal and dual starting sets.

Each pair of partition matroids represents one alternating chain. The only
perfect matching is known. At the start of the path phase one more element
is needed. Any shortest augmentation must give this same matching, so the
symmetric difference with it determines the shortest path length exactly.
"""
import argparse

from intersection import Instance, certify


def chain(k, dual):
    n = 2*k + (1 if dual else 2)
    edges = (1 << (2*k+1)) - 1
    short = ((1 << k)-1) << (k+1 if dual else 0)
    perfect = edges ^ short
    calls = [0, 0]

    def oracle(side):
        def independent(S):
            calls[side] += 1
            if S & ~edges:          # the optional extra element is a loop
                return False
            if dual:
                return not (S & short & (S << (k+1-side)))
            return not (S & short & (S >> (k+side)))
        return independent

    return n, perfect, oracle(1), oracle(0), calls


class Instrumented(Instance):
    def __init__(self, *args, optimum):
        super().__init__(*args)
        self.optimum = optimum   # used only by the test
        self.expected_distance = None
        self.paths = []

    def truncated(self, I, lower, limit):
        if self.expected_distance is None:
            self.expected_distance = (I ^ self.optimum).bit_count() + 1
        answer, labels = super().truncated(I, lower, limit)
        if answer is not None:
            self.paths.append(("short", len(answer)-1))
        return answer, labels

    def finish_one(self, I, rng, plan=None):
        answer, W = super().finish_one(I, rng, plan)
        if answer is not None:
            self.paths.append(("long", len(answer)-1))
        return answer, W


def check(dual, extra):
    # The primal auction replaces 2*K^2-1 edges. In the dual case two
    # more edges of the perfect matching are present after conversion.
    K = 16
    k = 15*K*K + 2*int(dual) + extra
    n, opt, A, B, tally = chain(k, dual)
    assert (n+1).bit_length() == 13 and (K-1)**3 < k-int(dual) <= K**3
    instance = Instrumented(n, A, B, optimum=opt)
    sol = instance.solve(seed=234 + 2*k + int(dual))
    c = sol.counts
    assert sum(tally) == c["queries"]
    assert c["queries"] == sum(c[s+"_queries"] for s in
                               ("setup", "auction", "short", "finish"))
    assert sol.selected == opt and certify(n, A, B, sol.selected, sol.cut)
    assert c["dual_auction"] == int(dual)
    assert c["K"] == K and c["H"] == 13*K*K + 2
    assert instance.expected_distance == 2*c["H"] + 2*extra
    assert instance.paths == [("long" if extra else "short", instance.expected_distance)]
    assert c["short_augments"] == 1-extra and c["long_augments"] == extra
    if extra:
        assert c["graph_trials"] > 0
    stage, length = instance.paths[0]
    print(f"n={n} dual={dual} cutoff={2*c['H']} path={length} stage={stage} "
          f"trials={c['graph_trials']} queries={c['queries']} certified=True", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--orientation", choices=["primal", "dual"])
    parser.add_argument("--stage", choices=["short", "long"])
    options = parser.parse_args()
    for dual in (False, True):
        if options.orientation not in (None, "dual" if dual else "primal"):
            continue
        for extra in (0, 1):
            if options.stage in (None, "long" if extra else "short"):
                check(dual, extra)

