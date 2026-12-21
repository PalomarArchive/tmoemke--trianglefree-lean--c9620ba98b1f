# A polynomial-time machine for both graph problems

The result concerns every finite simple undirected graph with arbitrary
signed rational edge weights. We maximize the sum of the weights of the
selected edges. A triangle-free simple 2-matching has degree at most two
everywhere and never contains all three edges of a triangle. A triangle-free
2-factor has degree exactly two everywhere.

**BitMatch.turing_machine** gives one deterministic multitape Turing
machine for both problems. Its state set, number of work tapes and
polynomial constants are fixed before the input is quantified. The
machine starts with blank work tapes, writes the answer and restores its
work tapes. Time and work space are bounded by the same polynomial on
every bit string, including strings that do not encode graphs.

## Reading the statement

[BitMatch.Solves](BitMatch/Dispatch.lean) specifies the two outputs.
[Raw.pack](BitMatch/Raw.lean) encodes the vertex count, a list of edges
and a list of prices in edge order. Each undirected edge is listed once,
smaller endpoint first. Vertex numbers start at zero. Counts and endpoint
labels are unary. Prices use signed binary numerators and positive binary
denominators in reduced form. The machine is given only a task bit followed
by this encoding.

| Task bit | Output |
| --- | --- |
| 0 | The m incidence bits of a maximum-weight triangle-free simple 2-matching |
| 1, factor exists | 1 followed by the m incidence bits of a maximum-weight triangle-free 2-factor |
| 1, no factor exists | 0 alone |

For the empty graph the matching answer is the empty string and the factor
answer is the single bit 1. An isolated vertex prevents a factor. A 3-cycle
has no triangle-free factor. All four edges of a 4-cycle must be selected
in a factor even if every price is negative. These cases are checked in
[Regressions](BitMatch/Regressions.lean). The time bound on malformed inputs
does not prescribe their output.

Let B count one sign bit per edge and the binary digits of the absolute
numerators and denominators, with one digit for a zero numerator. For S = n + m + B the
[tagged input length](BitMatch/Length.lean) lies between 2S + 3 and
3(S + 1)². With the same constants C and D, the time and space bounds are
C(L + 1)ᴰ on every string of length L and C(S + 1)ᴰ on encoded graphs.

## Why feasibility tests suffice

The [graph proof](TriangleFree/Construct.lean)
supplies an exact lift at each feasible incumbent M. A normalized nonzero
feasible difference pointing to N has objective

$$
\frac{w(N)-w(M)}{|M\mathbin{\triangle}N|}.
$$

When the section is nonempty, some such difference attains its maximum.
Its denominator divides $D=m!\prod_e \operatorname{den}(w_e)$, since the
number of changed edges lies between 1 and $m$. Its value is at most
$\sum_e |w_e|$.

We only need to find out how much we can improve. Start with zero
and [search](BitMatch/SearchRecover.lean) for the largest positive
integer $j$ for which the objective can reach at least $j/D$. Each test
adds one inequality. The [upper bound](BitMatch/SearchBounds.lean)
$D\sum_e |w_e|$ has polynomial bit length. If the section is empty
or its maximum is nonpositive, all positive thresholds fail and we keep
the incumbent. Otherwise $j/D$ is the exact maximum.

A positive optimum triggers one trial per edge. Each trial asks whether
that coordinate can be fixed at zero on the optimal face together with
all previously accepted zeros. The successful trials determine exactly
which edges to keep unchanged. Flipping the others realizes the
[recovery step](BitMatch/DecisionSpec.lean) from the graph proof.

## How the machine implements a trial

1. [Columns](BitMatch/CellsSpec.lean), [screening](BitMatch/ScreenSpec.lean)
   and the [dense matrix](BitMatch/DenseSpec.lean) reproduce the indexed
   lift. The budget is the fixed constant 462. Every visible
   triangle component is checked for the size bound, including those
   containing vertices that have yet to be queried.
2. [Normalization](BitMatch/Normal.lean) adds the elementary and signed-mass
   rows. [QuerySpec](BitMatch/QuerySpec.lean) identifies the threshold
   and face tests with the original mathematical predicates.
3. [Row clearing](RationalLP/RatRows.lean) multiplies each inequality,
   including its right-hand side, by a positive common denominator.
   This yields integer data A and b with unrestricted rational variables.
4. [Strict feasibility](RationalLP/StrictSpec.lean) adds a single
   variable $t$. Test $t>0$ and $CAp<(Cb+\mathbf{1})t$. A bounded
   Farkas certificate gives a choice of $C$ for which these tests
   are equivalent to feasibility of $Ax\le b$. The [LP guide](LP_GUIDE.md)
   gives the short proof. Here a failed row is found by scanning the
   matrix. The same [search](RationalLP/RankLoop.lean) later uses the
   graph optimizer to find a failed row for strong separation.
5. [Update](BitMatch/Update.lean) implements a whole round.
   [Outer](BitMatch/Outer.lean) repeats it for the graph proof's bounded
   number of rounds. Its state between rounds is a bit vector of length m.
   The [correctness proof](BitMatch/OuterSpec.lean) uses an abstract reply
   only to describe the already computed decisions. The machine takes no
   auxiliary input or LP oracle.
6. For factors every edge receives the same additional price
   $2(1+\sum_e |w_e|)$. This gives cardinality priority and preserves all
   comparisons at equal cardinality. A feasible 2-matching has n edges
   exactly when every vertex has degree two.

The result is a polynomial bit-time theorem. The fixed budget and dense
enumerations make the formal construction unsuitable as a practical solver.

## Strong separation

A [second bit machine](BitMatch/StrongSeparation.lean) reads the same
two problem selectors and graph encoding. The supplied rationals are
the coordinates of a point. It returns an empty word exactly on members
of the appropriate real polytope. Every nonempty answer is a list of
signed binary integers encoding a strictly violated inequality, beginning
with its right hand side. [The proof guide](SEPARATION.md) explains
how the optimization machine above supplies each query, why the search
terminates, and how the algorithm controls the bit lengths.
