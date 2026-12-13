# Faster Sequential and Parallel Algorithms for Matroid Intersection

This repository contains Lean proofs of the oracle bounds for sequential independence queries, parallel intersection and finding a basis, as well as sequential implementations and small parallel simulations. The paper contains the mathematical proofs independently of this repository.

## What is checked

| Result | Main Lean theorem | Statement |
| --- | --- | --- |
| Theorem 1 | [exact_matroid_intersection](lean/MatroidIntersection.lean) | A maximum common independent set and an optimality certificate, with expected and tail bounds on the number of independence queries |
| Theorem 3, independence | [BatchMI.parallel_seven_eleven](lean/IntersectionGrowth.lean) | Exact intersection in $\widetilde O(n^{7/11})$ rounds with polynomial total queries |
| Theorem 3, rank | [BatchMI.parallel_rank_half](lean/IntersectionGrowth.lean) | Exact intersection in $\widetilde O(n^{1/2})$ rounds with polynomial total queries |
| Theorem 4 | [BatchMI.parallel_greedy](lean/BasisGrowth.lean) and [BatchMI.parallel_basis](lean/BasisGrowth.lean) | Prescribed greedy order or an arbitrary basis, with $\widetilde O(n^{1/3})$ rounds and $\widetilde O(n)$ total independence queries on the same algorithm |

For Theorem 1 the bound for $r\ge 2$ is $O(n r^{2/3}\log n)$. The exported Lean statement includes the degenerate cases by adding constants in the finite bound. Theorem 2 has written proofs and Python tests. The Lean formalizations model queries by finite trees with arbitrary computation between queries. They prove the asymptotic guarantees using their own finite sampling schemes, parameters and cutoffs. The Python implementations have separate tests. No claim about wall-clock complexity follows from a query bound.

## Replay the proofs

Use Lean 4.33.1 via elan. The project pins Mathlib to revision
`0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run

~~~sh
cd lean
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true ../Audit.lean
lake env leanchecker -v --fresh Main
~~~

The [entry point](lean/Main.lean) imports all proof modules and prints the five theorems and their axiom dependencies. The [audit](Audit.lean) checks each module from the [manifest](modules.txt), including private declarations. The whitelist consists of propositional extensionality, classical choice and quotient soundness. It also specializes the parallel statements to ordinary Mathlib matroids and expands the answers, query counts and depth bounds. In the checked development this covers 5,361 declarations in 170 proof modules, excluding the entry point. The last command performs a fresh kernel replay.

## Reproduce the sequential checks

Use Python 3.10 or later, with assertions enabled. The scripts only require the standard library. Run from the repository root.

~~~sh
python3 -B example.py
python3 -B independence/check_sequential.py --full
python3 -B independence/verify.py
python3 -B rank/test_rankmi.py
python3 -B rank/test_log_saving.py
~~~

The exhaustive matroid-pair tests cover all 169,746 ordered pairs of labeled matroids with at most five elements, including the empty instance. Other checks exercise rank decoding, oracle counts, exchanges, certificates and path families. Small inputs typically end before the asymptotic subroutines are needed. Several tests therefore force a stage or a search on small instances to exercise it separately. These finite checks do not prove the complexity bounds.

For a larger test of the transition between short and long paths, run

~~~sh
python3 -B independence/sequential_cutoff.py
~~~

## Use the implementations

All subsets of the ground set $\{0,\ldots,n-1\}$ are nonnegative integer bit masks. The two oracle callbacks each take one such mask. See [the example](example.py) for the same bipartite graph solved by all three sequential algorithms.

* [Sequential independence](independence/sequential.py) uses two levels of sampled pivots. Its returned cut $W$ satisfies $\operatorname{rk}_1(E\setminus W)+\operatorname{rk}_2(W)=|S|$.
* [Deterministic rank](rank/rankmi.py) maintains the reachable layers of a shortest-path phase.
* [Randomized rank](rank/log_saving.py) uses truncated price stages with exact checkpoints and a deterministic finish. Both rank solvers return the first side $X$ of the certificate, so $\operatorname{rk}_1(X)+\operatorname{rk}_2(E\setminus X)=|S|$.

The implementations may terminate early on a verified certificate. The independence solver uses a constant-factor equivalent choice of the approximation and short-path parameters. The rank solver rounds the scale parameters to integers and exposes small-instance test hooks. The seeds in the example support reproducibility.


## Inspect individual phase invariants

To check the graph routine on all 4,096 directed bipartite graphs with three columns and two rows, as well as random graphs with additional known arcs, run

~~~sh
python3 -B independence/verify.py --full --only graphs
~~~

The [phase checker](rank/verify_phases.py) constructs all arcs explicitly, independently of the rank solver's layer searches. Starting from every common independent set for each input pair, it explores every extension of the current shortest-path phase. It checks both directions of the distance labels, every consecutive-layer arc, all nonloop sets, and all rank-loss marginals. It also tries disjoint copies of longer matching paths. The default enumerates through four elements. The larger run is

~~~sh
python3 -B rank/verify_phases.py --max-n 5
~~~

The run through five elements checks 1,411,012 choices of a pair and a common independent starting set, 4,146,460 shortest-path transitions and 164,848,246 single-element comparisons of rank losses. The additional matching instances have path lengths from 4 to 12.

## Parallel experiments on small matroids

The [parallel simulator](parallel/smoothing.py) draws logistic perturbations, fits the pair rules, rounds them jointly and completes the solution. The [integer-weight simulator](parallel/weighted.py) also checks the effect of shifting and rounding the split. The weighted corollary is a written proof outside the formalized statements. To run the matching example and fixed-seed checks, use

~~~sh
python3 -B parallel/smoothing.py
python3 -B parallel/test_smoothing.py 1000
python3 -B parallel/test_weighted.py 1000
~~~

The simulators count synchronous batches but execute the Python calls sequentially. They use floating-point perturbations, small training samples, a dynamic program over bit masks for the matching and a verified basis routine suited to small examples. They omit the asymptotic sample counts and depth cutoffs. They are intended to check individual decisions and exact answers on small instances. They can take exponential local time. Integer price certificates and weighted exchange lengths are checked with exact arithmetic.

