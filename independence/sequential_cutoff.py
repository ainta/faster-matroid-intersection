"""Test both sides of the actual 2H cutoff with the main algorithm."""
import argparse

from cutoff import chain
from sequential import Sequential, certify


class Trace(Sequential):
    def __init__(self, *args, optimum):
        super().__init__(*args)
        self.optimum = optimum  # used only to record the expected distance
        self.expected = None
        self.paths = []

    def truncated(self, I, lower, limit):
        if self.expected is None:
            # The unique optimum differs by exactly one augmenting path.
            self.expected = (I ^ self.optimum).bit_count() + 1
        path, labels = super().truncated(I, lower, limit)
        if path is not None:
            self.paths.append(("short", len(path)-1))
        return path, labels

    def augment_or_cut(self, I, *args, **kwargs):
        path, W = super().augment_or_cut(I, *args, **kwargs)
        if path is not None:
            self.paths.append(("long", len(path)-1))
        return path, W


def check(extra):
    K = 16
    k = 15*K*K + extra
    n, optimum, A, B, tally = chain(k, False)
    task = Trace(n, A, B, optimum=optimum)
    result = task.solve(seed=234 + 2*k)
    c = result.counts
    assert sum(tally) == c["queries"]
    assert c["queries"] == sum(c[x+"_queries"] for x in
                               ("setup", "auction", "short", "finish", "certificate"))
    assert result.selected == optimum and certify(n, A, B, optimum, result.cut)
    assert c["K"] == K and c["H"] == 13*K*K+2
    assert c["auction_size"] == optimum.bit_count()-1
    assert task.expected == 2*c["H"] + 2*extra
    assert task.paths == [("long" if extra else "short", task.expected)]
    assert c["short_augments"] == 1-extra and c["long_augments"] == extra
    assert bool(c["graph_trials"]) == bool(extra)
    stage, length = task.paths[0]
    print(f"n={n} cutoff={2*c['H']} path={length} stage={stage} "
          f"trials={c['graph_trials']} queries={c['queries']} certified=True", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--stage", choices=["short", "long"])
    options = parser.parse_args()
    for extra in (0, 1):
        if options.stage in (None, "long" if extra else "short"):
            check(extra)
