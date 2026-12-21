# Strong separation and the four tests

This revision of version 2.0.0 verifies the 13-vertex bound and the four tests from the appendix. It reduces the budget to 462 for both cone equalities and for the optimization machine.

The new [strong separation theorem](SEPARATION.md) takes a rational
point as input. For either real hull it certifies membership or returns
a strictly violated integer inequality. The proof includes all calls
to the optimizer, the search for prices, rounding, integer bit lengths
and conversion to a multitape Turing machine.

One deterministic multitape Turing machine now solves both weighted
triangle-free simple 2-matching and weighted triangle-free 2-factor
on every finite simple graph with signed rational edge weights.
The machine returns an optimal edge set or reports factor infeasibility.
Lean proves polynomial time and space, including the construction and
solution of the LPs. No LP oracle or running-time hypothesis is needed.

The cone equality holds in real edge space. The same bounded integer
matrix describes both the rational and real cones. Lean also verifies
that every real edge weighting admits integer prices bounded in magnitude by $(m+1)!$ preserving every
comparison and tie between edge sets. The time bound is for the finite
rational encoding.

The [independent specification](Challenge.lean) covers the two cone
equalities, the LP protocols, the optimization machine, short integral prices,
the real-weight corollary and strong separation. See [Solution.lean](Solution.lean)
for all seven proofs.

Both algorithms now use one search for a point satisfying strict
homogeneous inequalities. A single extra coordinate suffices to reduce
unrestricted rational feasibility to this problem. The graph optimizer
uses only positive improvement thresholds. The four tests use a single
component search per seed and no separate enumeration of chains.

The [RationalLP library](LP_GUIDE.md) can be used separately.
It decides rational linear feasibility with unrestricted variables,
including unbounded systems. Its own machine theorem is
`RationalLP.turing_machine`.

The proof uses Lean 4.37.0. Run `python3 verify.py` from the package
root to rebuild the local proofs, audit their axioms and compare the
seven statements. Use `python3 verify.py --lp-only` for the LP library.
See [BUILD.md](BUILD.md) and [DEPENDENCIES.md](DEPENDENCIES.md).

The cone proof uses four tests and budget 462. The communication
bounds for the LP reduction are separate from the machine bounds.
The dense construction is intended to establish polynomial complexity.
