# Changes in version 2.0.0

## Exact real weights

The [real-weight algorithm](StrongFace/RealOptimization.lean) solves both
graph problems with exact addition, subtraction and comparison with zero.
The number of arithmetic operations depends polynomially on the numbers
of vertices and edges alone. The integer prices constructed for a given
task preserve the whole optimal family, including ties. See the
[proof note](RealObjectives.pdf) for the reduction, the cost model and
the boundary between Lean and the accompanying mathematical analysis.

## Rational weights and strong separation

One deterministic [multitape Turing machine](MACHINE.md) now solves
both graph problems on signed rational input, including detection of
factor infeasibility. It constructs and solves the required linear
systems using the [rational LP library](LP_GUIDE.md).

A second [machine](SEPARATION.md) decides membership in the real convex
hull of either family at rational query points. For an exterior point it
returns a strictly violated integer inequality. Lean proves polynomial
time and space in the input length for both machines.

## Cone equality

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

## Verification

Run `python3 verify.py` to rebuild the local proofs, audit their axioms
and compare all 20 theorems and three implementation types with the
[isolated specification](Challenge.lean). The
[verification record](verification/README.md) includes the direct
kernel checks. See [BUILD.md](BUILD.md) for requirements.
