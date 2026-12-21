# Rational linear feasibility

`import RationalLP` provides a polynomial-time decision procedure for

$$
\exists x\in\mathbb Q^n\quad Ax\le b,
\qquad A\in\mathbb Q^{m\times n},\quad b\in\mathbb Q^m.
$$

Variables may have either sign. The feasible region may be unbounded.
Either dimension may be zero. The procedure returns a decision bit.
An application that needs an optimizer must also justify how it
recovers one. [The graph application](MACHINE.md) does this using
a bound on denominators and a sequence of tests on the optimal face.

## Using the library

Run `python3 verify.py --lp-only` to build and audit just the library
and [its tests](LPTests.lean). To use it in another Lean development,
keep the [pinned packages](lake-manifest.json) and toolchain. The only
local sources needed by the import are [RationalLP.lean](RationalLP.lean)
and the [RationalLP directory](RationalLP). No graph module is imported.

* For composition, [qfeas_spec](RationalLP/Feasibility.lean) gives the
  decision rule on a column count and a list of rows paired with their
  right-hand sides. [qfeas_time](RationalLP/RatRows.lean) supplies the
  corresponding `ComputableInPolyTime` proof.
* For encoded input, [decideBits_spec](RationalLP/Machine.lean) states
  the same equivalence for a single output bit. The column count is
  unary and the signed rationals are in reduced binary form.
* [RationalLP.turing_machine](RationalLP/Machine.lean) gives one finite
  deterministic machine for all dimensions. It bounds time and space
  on every string and proves correctness on encodings of systems.

For example, $2x/3\le-1/2$ admits the solution $x=-3/4$.
This proof is included in the regression tests.

```lean
import RationalLP
open RationalLP

example :
    decideBits (input (fun (_ : Fin 1) (_ : Fin 1) => 2/3) (fun _ => -1/2)) = [true] := by
  refine (decideBits_spec _ _).mpr ⟨fun _ => -3/4,?_⟩
  intro i
  norm_num
```

## One search for both problems

[Clearing denominators](RationalLP/RatRows.lean) in each row gives
integer $A,b$. We want to decide $Ax\le b$ with $n$ unrestricted
variables and $r$ rows. The [search procedure](RationalLP/RankLoop.lean)
only knows how to make every row product strictly positive. How can
it handle an equality, even one that holds throughout the feasible set?

Let $B$ bound the absolute values of the entries of $A$ and $b$. Put

$$
 U(s,t)=s^s(t(B+1)^2+1)^s, \qquad C=1+rU(r,n+1).
$$

We use $0^0=1$. The [compiled system](RationalLP/StrictRows.lean)
has just one extra variable and one extra row. It asks for

$$
             t>0,\qquad CAp<(Cb+\mathbf{1})t.
$$

**If the original system is feasible**, a [small solution](DEPENDENCIES.md#imported-results)
$p/t$ has integer numerators and positive denominator, all of magnitude
at most $U(2n+r,r)$. Multiplying $Ap\le bt$ by $C$ gives the strict
system with slack at least $t$ in each of the original rows.

**If it is infeasible**, the small Farkas certificate theorem gives
an integer vector $y\ge0$ with $y^T A=0$, $y^T b\le -1$ and
$y_i\le U(r,n+1)$. In particular $\sum_i y_i<C$. Multiplying the
proposed inequalities by $y$ and adding would give

$$
      0\le (C y^T b+\textstyle\sum_i y_i)t<0.
$$

This proves [equivalence](RationalLP/StrictSpec.lean), including empty
systems, unbounded regions and sets with empty interior. The witness
bounds come from the pinned library. The algorithm never has to find
a Farkas certificate.

## Why the reduction takes polynomial time

The binary lengths of $C$ and both bounds are polynomial in the input
length. The [row scan](RationalLP/StrictTime.lean) returns a row whose
product with the proposed vector is nonpositive, or reports success.
[RankBox](RationalLP/RankBox.lean) uses a bound on the product of the
largest solution entry and one more than the largest row entry.
[RankProgress](RationalLP/RankProgress.lean) bounds the number of failed
queries if a solution within that bound exists.
[RankTime](RationalLP/RankTime.lean) includes the bit complexity of
each update and the guard that controls malformed inputs.

The [strong separator](SEPARATION.md) uses exactly the same search.
There the list of rows can be exponential. Maximizing a linear objective
over the feasible incidence vectors supplies one failed row or a cut.
The optimization machine in turn calls the solver above on explicit
matrices. Its scans have no graph dependency, so there is no circularity.
