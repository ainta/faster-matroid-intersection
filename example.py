"""Solve one bipartite matching instance with the three sequential oracles."""
from pathlib import Path
from random import Random
import sys

root = Path(__file__).resolve().parent
sys.path[:0] = [str(root / path) for path in ("independence", "rank")]
from sequential import solve
from rankmi import intersect
from log_saving import log_saving


def partition_rank(labels):
    def rank(mask):
        return len({v for j, v in enumerate(labels) if mask & (1 << j)})
    return rank


def main():
    # The first two disjoint edges lead the greedy scan to a size-two matching.
    edges = [(0, 0), (1, 1), (2, 0), (0, 1), (1, 2)]
    n = len(edges)
    full = (1 << n) - 1
    f, g = (partition_rank(side) for side in zip(*edges))

    def check(label, selected, first_side):
        size = selected.bit_count()
        assert size == f(selected) == g(selected)
        assert size == f(first_side) + g(full ^ first_side)
        assert size == 3
        print(label, [e for j, e in enumerate(edges) if selected & (1 << j)])

    answer = solve(n, lambda m: f(m) == m.bit_count(),
                   lambda m: g(m) == m.bit_count(), seed=17)
    check("Independence", answer.selected, full ^ answer.cut)
    answer = intersect(n, f, g)
    check("Deterministic rank", answer.common, answer.first_side)
    answer = log_saving(n, f, g, rng=Random(17))
    check("Las Vegas rank", answer.common, answer.first_side)


if __name__ == "__main__":
    main()

