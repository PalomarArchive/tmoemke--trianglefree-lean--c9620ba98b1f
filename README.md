# Weighted triangle-free 2-matchings and 2-factors in Lean

Tobias Mömke · University of Augsburg

[Paper](https://arxiv.org/abs/2612.28292) · [Real-weight proof note](RealObjectives.pdf) · [Theorem statements](Challenge.lean) · [Build instructions](BUILD.md) · [Verification record](verification/README.md)

**On every finite simple undirected graph, one can optimize arbitrary signed
real edge weights over triangle-free simple 2-matchings and 2-factors.**
The algorithm returns an optimal edge set or reports that no triangle-free
2-factor exists. There are no restrictions on vertex degrees, on how
triangles overlap, on weight magnitudes or on gaps between distinct values.

A simple 2-matching is a set of edges meeting each vertex at most twice.
A 2-factor meets each vertex exactly twice. In both problems the selected
edges must contain no triangle.

| Problem | Computational guarantee |
| --- | --- |
| [Optimization with real weights](StrongFace/RealOptimization.lean) | With exact addition, subtraction and comparison with zero, the number of arithmetic operations is polynomial in the vertex and edge counts alone. |
| [Optimization with rational weights](MACHINE.md) | A deterministic multitape Turing machine runs in polynomial time and space in the input length, including construction and solution of the linear systems. |
| [Strong separation](SEPARATION.md) | At a rational query point, a second polynomial-time machine decides membership in either real polytope or returns a strictly violated integer inequality. |

For rational weights the real-weight algorithm is strongly polynomial in
the arithmetic model. The cost of reading and processing their binary
encodings still depends on their length. Arbitrary real inputs require
access to exact comparisons. The Turing machine operates on finite encodings.

## From real weights to integer objectives

Let $X\subseteq\{0,1\}^m$ be a nonempty family for which we can maximize
integer objectives. Given $w\in\mathbb R^m$, the [reduction](StrongFace/FaceMain.lean)
constructs an integer vector $b$ satisfying

$$
\operatorname*{argmax}_{x\in X} b^\top x
= \operatorname*{argmax}_{x\in X} w^\top x .
$$

This equality preserves **every optimal tie**. For the two graph problems,
the verified rational optimizer supplies the integer optimization calls.
The constructed prices can depend on the graph and on the chosen task.

Rounding alone can lose information. On the binary square, replacing the
second weight of $(1,-2^{-1024})$ by zero introduces a spurious tie between
$(1,0)$ and $(1,1)$. The algorithm uses rounded prices to find a face that
contains every true maximizer. On this face it transforms the objective
so that all surviving value differences are scaled by the same positive
factor and fewer coordinates remain active. At most $m$ passes suffice.

The [batched algorithm](StrongFace/FaceSchedule.lean) uses at most
$2+m(1+2m(m+1))$ integer optimization calls, including a feasibility
test and a final call. It makes at most $m[m((m+2)^2(6m+4)+4)+1]$
sign queries. Every coefficient in these queries and integer objectives
has absolute value at most $2^{(m+2)^3(6m+9)}$.

A [separate existence theorem](PROOF_GUIDE.md#short-integral-prices)
gives one integer objective of magnitude at most $(m+1)!$ per coordinate
that preserves **all** comparisons between subsets of edges. The constructive
algorithm only needs to preserve the optimal set of the given family.

## What Lean verifies

The [main graph theorem](StrongFace/FaceStrong.lean#L101) proves optimality
or justified failure and gives a polynomial instruction bound for the
compiled array program. Lean also verifies the two-register sign program,
the time and space of the bit machine on each integer optimization request,
and bounds on register lengths for rational inputs.

The [proof note](RealObjectives.pdf) ([LaTeX source](RealObjectives.tex))
gives the mathematical arguments for generating the program and dimension
tables, formatting requests and bounding the bit cost of integer temporaries.
Section 5 details the formal guarantees. The two refinements in Section 6
are separate mathematical arguments.

The [comparison configuration](comparator.json) lists 20 theorems.
The [solution module](StrongFace.lean) imports their proofs, including
the seven earlier results in [Solution.lean](Solution.lean).
The [specification](Challenge.lean) compiles separately. It leaves 20 proofs
and three algorithm implementations open. No proof module imports it.

| Selected theorem | Proof |
| --- | --- |
| Equality of all maximizer sets for a binary family | [`binary_reduction`](StrongFace/FaceMain.lean#L35) |
| Exact real optimization on graphs | [`real_optimization`](StrongFace/RealOptimization.lean#L36) |
| Query counts and cost of real and integer requests | [`exact_real_reduction`](StrongFace/FaceSchedule.lean#L181) |
| Correctness and cost of the compiled algorithm | [`metered_graph_optimization`](StrongFace/FaceStrong.lean#L101) |
| Rational register lengths after every instruction | [`clipped_registers`](StrongFace/FaceStrong.lean#L62) |
| Exact optimization in polynomial bit time and space | [`exact_optimization_on_turing_machine`](Solution.lean#L723) |
| Strong separation for both real polytopes | [`strong_separation_on_turing_machine`](Solution.lean#L868) |
| Simultaneous real and rational cone equality | [`exact_real_incumbent_cone`](Solution.lean#L227) |
| Rational cone and explicit size bounds | [`exact_bounded_incumbent_cone`](Solution.lean#L78) |
| Integer weights preserving the order of all subsets | [`short_integral_prices`](Solution.lean#L758) |
| Optimization using a finite representation of real weights | [`exact_optimization_with_real_prices`](Solution.lean#L819) |
| Correctness and communication bounds for the two LP-query programs | [`exact_optimization_with_lp_programs`](Solution.lean#L628) |

## The rational optimizer and strong separation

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

For a rational query point $x$ outside either real hull $P$, the
separation machine returns integer $a,b$ with

$$
a^\top z\le b\quad (z\in P),\qquad a^\top x>b.
$$

If the factor polytope is empty, the inequality $0\le -1$ separates
every point. Both bit machines have polynomial time and space bounds
on all input strings and specify their answers on valid encodings.
The dense constructions have large exponents.

## Reproduce the verification

With Git, [Elan](https://lean-lang.org/install/) and Python 3.9 or later
installed, run the following commands at the repository root.

```sh
elan toolchain install leanprover/lean4:v4.37.0
python3 verify.py
```

The [local audit](verification/README.md) covered 12,515 theorem
declarations across 1,361 local modules. Only `propext`, `Classical.choice`
and `Quot.sound` were permitted. Use `python3 verify.py --lp-only` for
the standalone [rational LP library](LP_GUIDE.md), or `python3 stress.py`
for the finite regression tests of the real-weight reduction.
See [BUILD.md](BUILD.md) for the comparison and independent kernel checks.

## Citation and provenance

The [first version of the paper](https://arxiv.org/abs/2612.28292v1)
describes [v1.0.1](https://github.com/tmoemke/trianglefree-lean/releases/tag/v1.0.1).
The [version 2 notes](RELEASE_NOTES.md) explain the changes to the
graph proof, the machine theorems and the extension to real weights.

Please cite [*Weighted Triangle-Free 2-Matchings*](https://arxiv.org/abs/2612.28292)
and the software version you used. See [CITATION.cff](CITATION.cff)
and the [Zenodo archive](https://doi.org/10.5281/zenodo.25293607).

Tobias Mömke directed the project with substantial AI assistance in
research, proof development, Lean formalization, verification and
documentation. See [formalization metadata](formalization.yaml) and
[sources and dependencies](DEPENDENCIES.md).
The code is available under the [Apache 2.0 license](LICENSE).
