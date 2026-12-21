# Strong separation in the original edge space

[The public statement](Challenge.lean) and [its proof](Solution.lean) are
named `TriangleFreePublication.strong_separation_on_turing_machine`.
One finite deterministic multitape Turing machine handles the two real
convex hulls. Its only inputs are the problem bit, a finite simple graph
and a rational point in edge order. The theorem quantifies over every
graph and point after fixing the machine and polynomial bounds.

The first input bit selects matchings (false) or factors (true). The
rest has the [optimization input format](BitMatch/Raw.lean), with the
query point in place of the price vector. The empty string certifies
membership. A nonempty answer encodes an integer list
$[b,p_1,\ldots,p_m]$ in signed binary, as defined by
`MachineInput.cut`. The output satisfies

$$
p^T z \le b\quad(z\in P),\qquad b < p^T x.
$$

The first inequality holds on the entire real hull. When the family is
empty, the answer is the valid contradiction $0\le -1$. This convention
also works when $m=0$. The input point can lie anywhere in rational
edge space. No full-dimensionality assumption or initial feasible
factor is needed.

## Searching for a normal

Write $a_X=d(x-X)$, where $d$ is the product of the coordinate
denominators and $X$ is a feasible incidence vector. Every $a_X$ is
integral. Given integer prices $p$, find a maximizer of $p^T X$ with
the [verified optimizer](BitMatch/Theorem.lean). If $p^T x>p^T X$,
return $b=p^T X$ and $p$. Otherwise $a_X^T p\le0$.
[One call](BitMatch/RankOracleSpec.lean) thus checks every row without
constructing a list of the feasible edge sets.

[The short witness lemma](TriangleFree/SeparateHull.lean) gives an
integer solution to $a_X^T p>0$ for every exterior point, with
$|p_i|\le m!$. The proof selects a maximizing word at a strict real
separator and preserves that word's optimality inside a unit box.
The active constraints have entries in $\{0,1,-1\}$. This makes
[Cramer's rule](TriangleFree/SeparateCramer.lean) applicable even when
the hull has smaller dimension. The bound is used in the proof of
termination. The algorithm can return larger integers.

## Rescaling and termination

The [same strict solver](RationalLP/RankLoop.lean) handles ordinary
[linear inequalities](LP_GUIDE.md). In that application the rows
are listed explicitly. Here the [optimizer](BitMatch/RankOracleSpec.lean)
supplies a failed row on demand. The proof only needs the sizes of
a row and one possible strict solution.

The algorithm starts with $A=I$ and $y=0$. It tests the price vector
$A^T y$. For a failed row $a$, scale $Aa$ to maximum norm $K$ and
round each coordinate down to obtain $v$, taking $v=0$ for a zero row.
Replace $A$ by $(DI-vv^T)A$ and $y$ by $y+v$. The
[constants](RationalLP/RankCore.lean) are polynomials in the
dimension and input length.

The proof follows the inverse transformations on strict witnesses.
At every failure for an exterior point the transformed row is nonzero.
The determinant grows, while the accumulated rounding error leaves
the witnesses in a bounded box. Perturbing one witness along each
coordinate axis bounds every entry of the inverse transformation.
The two determinant bounds are incompatible after the prescribed
number of iterations. See [the combined proof](RationalLP/RankProgress.lean).

| Obligation | Lean sources |
| --- | --- |
| Preserve the strict margins under perturbation | [RankBox](RationalLP/RankBox.lean) |
| Bound the sum of rounded rows | [RankRound](RationalLP/RankRound.lean) |
| Bound the movement of each witness | [RankCredit](RationalLP/RankCredit.lean) |
| Compare the determinant bounds | [RankDet](RationalLP/RankDet.lean), [RankLimit](RationalLP/RankLimit.lean) |
| Implement integer matrix operations | [RankMatrixData](RationalLP/RankMatrixData.lean), [RankMatrix](RationalLP/RankMatrix.lean) |
| Bound persistent binary state on all inputs | [RankSize](RationalLP/RankSize.lean), [RankLoop](RationalLP/RankLoop.lean) |
| Compose with the optimizer and clean the tapes | [Search time](RationalLP/RankTime.lean), [RankTime](BitMatch/RankTime.lean), [StrongSeparation](BitMatch/StrongSeparation.lean) |
| Exercise rounding, ties, strictness and zero dimensions | [RankTests](BitMatch/RankTests.lean) |

Both the search and optimizer have polynomial time and space bounds
on all strings. The interpretation of the answer concerns valid
encodings. The [small examples](BitMatch/RankTests.lean) test the
arithmetic and control flow. They do not measure the performance of
the full dense optimizer.
