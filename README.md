# Weighted triangle-free 2-matchings and 2-factors in Lean

Tobias Mömke · University of Augsburg

[Paper](https://arxiv.org/abs/2612.28292) · [Theorem statements](Challenge.lean) · [Proofs](Solution.lean) · [Build instructions](BUILD.md) · [Verification record](verification/README.md)

**Lean verifies polynomial-time algorithms for exact optimization and
strong separation** for triangle-free simple 2-matchings and 2-factors.
The proofs cover every finite simple undirected graph, with no restriction
on vertex degrees or on how triangles overlap.

A *triangle-free simple 2-matching* is a set of edges that contains no
triangle and meets each vertex at most twice. A *triangle-free 2-factor*
meets every vertex exactly twice and contains no triangle.

## What the machines compute

**Optimization.** Given signed rational edge weights, one deterministic
multitape Turing machine returns the incidence vector of a maximum-weight
triangle-free 2-matching or 2-factor, according to a task bit. In factor
mode it reports infeasibility exactly when no such factor exists.
The [proof](MACHINE.md) covers the entire computation, including the
construction and solution of the linear systems. It assumes no LP oracle.

**Strong separation.** Let $P$ be the real convex hull of the incidence
vectors for either problem. Given a rational point $x$ in the original
edge coordinates, a second [machine](SEPARATION.md) reports membership
or returns an integer vector $a$ and integer $b$ satisfying

$$
a^\top z \le b \quad (z \in P), \qquad a^\top x > b.
$$

This includes lower-dimensional polytopes. If there is no feasible
factor, the inequality $0 \le -1$ separates every point from the empty
factor polytope.

For both machines the time and space bounds hold on every bit string.
On valid encodings they are polynomial in the numbers of vertices and
edges and the total binary length of the rational weights or query
coordinates. The dense construction has very large exponents and is
intended as a proof of polynomial complexity.

## How the proof works

Let $\mathcal M$ be the family of triangle-free simple 2-matchings.
For every $M \in \mathcal M$ and every fixed integer $k \ge 462$, the
[graph construction](PROOF_GUIDE.md) gives a polynomial-size homogeneous
linear system with integer coefficients of magnitude at most $k$.
Its projection onto the edge coordinates is exactly

$$
\operatorname{cone}\{\chi^X - \chi^M : X \in \mathcal M\}.
$$

The same matrix works over the rationals and the reals. The optimizer
evaluates a move from $M$ to $X$ by its gain per changed edge,

$$
\frac{w(X)-w(M)}{|X \mathbin{\triangle} M|} \qquad (X \ne M).
$$

The algorithm tests positive thresholds on a normalized section of the
cone. If none can be met, $M$ is optimal. Otherwise, at the best attainable
value it tests which coordinates can stay fixed and flips the remaining
edges. For factors, a uniform bonus per edge gives priority to cardinality
while preserving the order of all factors.

A single [search algorithm](RationalLP/RankLoop.lean) for strict homogeneous
inequalities serves two purposes. To decide feasibility of an explicit rational
system, the algorithm scans the rows of a transformed system for a
violated constraint. To separate $x$ from a nonempty hull, it tests a
candidate normal $a$ by maximizing $a^\top \chi^X$ over feasible sets.
If the maximum is below $a^\top x$, it gives the right-hand side of a
cut. Otherwise the maximizer supplies a failed constraint for the search.
The optimizer itself uses only the explicit [feasibility procedure](LP_GUIDE.md).

## What changed in version 2.0.0

The [first version of the paper](https://arxiv.org/abs/2612.28292v1)
describes [v1.0.1](https://github.com/tmoemke/trianglefree-lean/releases/tag/v1.0.1).
That release verified the rational cone and the reduction to exact LP.
Version 2 adds the machine proofs, strong separation and the real cone.

The earlier Lean proof used six local tests and $k \ge 3391$.
Proposition 43 of the paper gave four tests with $k \ge 751$.
Lean now verifies the [four tests](TriangleFree/StarSystem.lean),
including the [13-vertex bound](TriangleFree/VisibleThirteen.lean).
A [single search](TriangleFree/InspectReach.lean) from each visible
triangle finds its whole component or detects that it spans more than
13 vertices. For triangles sharing an edge, the [comparison argument](BookCredits.md)
assigns charges before grouping the changes. Reusing local answers and
retaining only the observations needed for each comparison reduces the
[budget](QueryBudget.md) to $3 \cdot 154 = 462$ vertex queries per
record. This bound concerns the lift. The number of LP calls is
[analyzed separately](PROOF_GUIDE.md#size-of-the-reduction).

For **arbitrary real edge weights** on $m$ edges, a single integer vector
with entries of magnitude at most $(m+1)!$ preserves every comparison
and tie between subsets of edges. This [existence theorem](PROOF_GUIDE.md#short-integral-prices)
allows the same representation for both tasks. The machine takes the
finite representation as input. Computing it from arbitrary unencoded
reals lies outside the theorem.

## Where to check the results

The seven statements in [Challenge.lean](Challenge.lean) use the namespace
`TriangleFreePublication`. The links below lead to their proofs.

| Result | Declaration |
| --- | --- |
| Exact optimization in polynomial bit time and space | [`exact_optimization_on_turing_machine`](Solution.lean#L719) |
| Strong separation for both real polytopes | [`strong_separation_on_turing_machine`](Solution.lean#L864) |
| Simultaneous real and rational cone equality | [`exact_real_incumbent_cone`](Solution.lean#L223) |
| Rational cone and explicit size bounds | [`exact_bounded_incumbent_cone`](Solution.lean#L74) |
| Integer weights preserving the order of all subsets | [`short_integral_prices`](Solution.lean#L754) |
| Optimization using a finite representation of real weights | [`exact_optimization_with_real_prices`](Solution.lean#L815) |
| Correctness and communication bounds for the two LP-query programs | [`exact_optimization_with_lp_programs`](Solution.lean#L624) |

Only the independent specification contains `sorry`, one placeholder per
statement. No proof imports it. The verifier audits the proofs and
compares the seven results with the separately compiled specification.

## Reproduce the verification

With Git, [Elan](https://lean-lang.org/install/) and Python 3.9 or later
installed, run these commands from the repository root.

```sh
elan toolchain install leanprover/lean4:v4.37.0
python3 verify.py
```

The [recorded build](verification/README.md) audited 10,765 theorem
declarations across 1,325 local modules. Only `propext`, `Classical.choice`
and `Quot.sound` occur as axioms. To check the standalone
[`RationalLP.turing_machine`](RationalLP/Machine.lean) theorem and its
library independently, run `python3 verify.py --lp-only`.

## Citation and provenance

Please cite [*Weighted Triangle-Free 2-Matchings*](https://arxiv.org/abs/2612.28292)
and the software version you used. See [CITATION.cff](CITATION.cff)
and the [Zenodo archive](https://doi.org/10.5281/zenodo.25293607).

Tobias Mömke directed the project with substantial AI assistance in
research, proof development, Lean formalization, verification and
documentation. See [formalization metadata](formalization.yaml) and
[sources and dependencies](DEPENDENCIES.md).
The code is available under the [Apache 2.0 license](LICENSE).
