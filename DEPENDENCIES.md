# Sources and dependencies

This package accompanies Tobias Mömke, *Weighted Triangle-Free 2-Matchings*.
The graph development continues the [original Lean proof](https://github.com/tmoemke/trianglefree-lean).
It uses the four-test construction with a fixed budget of 462. The
[graph definitions](TriangleFree/Graph.lean) and [independent statements](Challenge.lean)
make precise which problems are solved. Katarzyna Paluch,
[Triangle-free 2-matchings](https://arxiv.org/abs/2311.13590v9), provides
background on the unweighted problem. The paper gives the full bibliography
for the graph arguments.

## What this release proves

The [LP library](RationalLP.lean) decides feasibility of weak rational linear
inequalities. The [graph algorithm](BitMatch/Theorem.lean) uses these decisions
to recover an optimal matching or factor. Both proofs are included here.
The [LP-query programs](Protocol.lean) remain available for comparison with
the reduction in the paper. Their communication bounds apply to those
programs. The bit machine has a separate time and space proof.

One [integer rescaling procedure](RationalLP/RankProgress.lean) handles
both rational feasibility and strong separation. It searches for a
vector whose product with every row is strictly positive.
For background on rescaling, see Sergei Chubanov,
[A polynomial projection algorithm for linear feasibility problems](https://doi.org/10.1007/s10107-014-0823-8),
*Mathematical Programming* 153 (2015), 687–713. The present procedure
updates an integer matrix and a running sum of rounded rows.
The [proof](LP_GUIDE.md) covers feasibility without any assumption
about an external solver.

The [real-weight reduction](StrongFace/FaceMain.lean) uses the graph
optimizer on integer objectives and a [two-register program](StrongFace/FaceRealAdd.lean)
for signs of linear forms. Its [proof note](RealObjectives.pdf) identifies
the cost estimates proved separately from Lean. The included
[regression tests](stress.py) use the Python standard library.

## Pinned software

[The toolchain](lean-toolchain), [Lake configuration](lakefile.toml) and
[package manifest](lake-manifest.json) fix the inputs. The build obtains
the public libraries separately. The links below identify the revisions
used in this release.

| Component | Role |
| --- | --- |
| [Lean 4.37.0](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d) | Proof checking and Lake |
| [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/f18cfe4f675c142f9502e3cc33191ad2d4212ee0) | Machine complexity, arithmetic and rational linear algebra |
| [CSLib](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603) | Encodings and the multitape machine model |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) | Finite sums, linear algebra, convex separation, graphs and tactics |

The source distribution carries the [Apache 2.0 license](LICENSE).
The libraries retain their own licenses and notices, including the
[CSLib Frontier license](https://github.com/cslib-community/cslib-frontier/blob/f18cfe4f675c142f9502e3cc33191ad2d4212ee0/LICENSE)
and [NOTICE](https://github.com/cslib-community/cslib-frontier/blob/f18cfe4f675c142f9502e3cc33191ad2d4212ee0/NOTICE).
The manifest also pins Batteries, Qq, aesop, ProofWidgets, importGraph,
LeanSearchClient and plausible (Apache 2.0) and lean4-cli (MIT).

## Imported results

**Machine model.** The independent theorem uses CSLib's
[deterministic machines](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean)
by Christian Reitwiessner, Samuel Schlesinger and Aviv Bar Natan and
[tidy computations](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/Cslib/Computability/Machines/Turing/MultiTape/Plumbing/Tidy/Defs.lean)
by Christian Reitwiessner. The [model description](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/Cslib/Computability/Machines/Turing/MultiTape/Configuration.lean)
draws on Christos H. Papadimitriou, *Computational Complexity* (1994),
Section 2.3, and Sanjeev Arora and Boaz Barak, *Computational Complexity.
A Modern Approach* (2009), Claim 1.4. The proof uses the
[encoding library](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/Cslib/Computability/Encoding/Basic.lean)
and Samuel Schlesinger's [tidy normal form](https://github.com/cslib-community/cslib-frontier/blob/f18cfe4f675c142f9502e3cc33191ad2d4212ee0/CslibFrontier/Computability/Machines/Turing/MultiTape/Combinators/TidyNormalForm.lean).

**Size bounds.** Samuel Schlesinger's
[BasicSolution](https://github.com/cslib-community/cslib-frontier/blob/f18cfe4f675c142f9502e3cc33191ad2d4212ee0/CslibFrontier/Foundations/LinearAlgebra/Matrix/BasicSolution.lean)
provides `Matrix.exists_int_mulVec_le` and
`Matrix.exists_int_farkas_certificate`. The first bounds a rational
solution. The second bounds an integral certificate of infeasibility.
Both enter the [strict reduction](RationalLP/StrictSpec.lean).
The proof of short prices and normals uses the determinant bounds in
[Cramer](https://github.com/cslib-community/cslib-frontier/blob/f18cfe4f675c142f9502e3cc33191ad2d4212ee0/CslibFrontier/Foundations/LinearAlgebra/Matrix/Cramer.lean).
For background see Alexander Schrijver, *Theory of Linear and Integer
Programming*, Wiley (1986), Sections 3.2, 3.3 and 10.1.

**Bit operations.** The proof uses the [polynomial-time library](https://github.com/cslib-community/cslib-frontier/tree/f18cfe4f675c142f9502e3cc33191ad2d4212ee0/CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime)
for table lookup, list operations, bounded folds and iteration, signed
binary arithmetic and rational sums. Contributors to these routines
include Erik Demaine, Edward Lockhart, Christian Reitwiessner, Samuel
Schlesinger and Karn Seth. The [binary GCD module](https://github.com/cslib-community/cslib-frontier/blob/f18cfe4f675c142f9502e3cc33191ad2d4212ee0/CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Gcd.lean)
credits OpenAI, Samuel Schlesinger and Karn Seth. Its
`gcd_product_halving` lemma comes from OpenAI's
[Rational matrix hitting lists for noncommutative rational formulas](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Computability/RationalHitting)
via [Schlesinger's port](https://github.com/SamuelSchlesinger/complexitylib-v1/tree/add0aca8ee0d71e68969f2cb45cf91554a50f787/Complexitylib/RationalHitting).
For the references of the imported modules see the upstream
[CSLib](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/references.bib)
and [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/blob/f18cfe4f675c142f9502e3cc33191ad2d4212ee0/references.bib)
bibliographies.

## Strong separation

The general equivalence of optimization and separation is classical.
See Grötschel, Lovász and Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Theorem 6.4.9, as cited in the paper. The proof here treats
finite binary families directly. It uses Mathlib's geometric separation
of a point from a compact convex set to obtain an initial existence
statement, [Cramer's rule](TriangleFree/SeparateCramer.lean) for the
coefficient bound, and [integer updates](RationalLP/RankMatrix.lean) to find
a cut in polynomial bit time. The optimizer is the verified machine of
this package. The determinant argument and the bounds on iterated
binary data are included in [the separation proof](SEPARATION.md).
