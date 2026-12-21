# Graph proof and LP reduction

The graph argument reduces optimization to rational linear programming.
The [machine proof](MACHINE.md) implements all the required decisions.
The [separation proof](SEPARATION.md) uses the verified optimizer for both polytopes.

## Real directions

The matrix in [the construction](TriangleFree/Construct.lean) has
integer entries. The variables, including the auxiliary variables, may
be arbitrary reals. The theorem `exact_real_incumbent_cone` in
[Solution.lean](Solution.lean) uses precisely this matrix.

Here is the scalar extension argument. Track the slacks of the homogeneous
inequalities and the absolute values of the edge coordinates. Choose a
basis of their rational span together with the other coordinates of the
point. Replace the basis values by nearby rationals and extend linearly
over the rationals. A sufficiently close choice preserves every strict
sign in the finite list. Every zero stays zero by linearity.

Subtract the largest nonnegative multiple of this rational point
that keeps the tracked quantities nonnegative. It is the minimum
of the ratios of the positive tracked values to their rational
images. A positive entry vanishes and no zero entry becomes positive.
Continue until all edge coordinates vanish. This expresses the
projection as a conic combination of rational projected points.
Apply the same argument to the nonnegative coefficients of the
matching differences for the converse. See
[ScalarExtension.lean](Solution/ScalarExtension.lean).

### Short integral prices

How large must the weights be to distinguish all edge sets in the same
way as a real weighting $w$? In fact integers of magnitude at most
$(m+1)!$ suffice, where $m$ is the number of edges. This one vector
works simultaneously for all graphs with those edge indices.

For every pair $X,Y$ with $w(X)\le w(Y)$ impose
$$
p(X)+\mathbf{1}_{w(X)<w(Y)}t\le p(Y).
$$
For ties we impose both orders. We can take $p=w$ and $t$ equal to the
smallest positive gap, or one if all sets tie. The rows have entries
in $\{-1,0,1\}$. Applying the [same lemma used in separation](TriangleFree/SeparateDirection.lean)
with objective $t$ gives an integral solution in dimension $m+1$, with
$t>0$ and all entries of magnitude at most $(m+1)!$. Thus $p$ preserves
strict comparisons as well as ties.

This argument proves existence. The machine takes the finite price
vector as input. The [real-weight algorithm](StrongFace/RealOptimization.lean)
constructs integer prices for the chosen feasible family. These prices
preserve the entire set of maximizers. Comparisons among other solutions
may change. The [proof note](RealObjectives.pdf) explains the exact
arithmetic operations and the two different coefficient bounds.

## Exact optimization on arbitrary finite simple graphs

**[Graph.optimize_graph](TriangleFree/ExactOptimization.lean)** proves correctness of two algorithms for any numbered finite simple graph and any signed rational edge weights. At this stage the proof uses the [specification](TriangleFree/BinaryOracle.lean) of an ordinary rational LP solver. The [machine proof](MACHINE.md) discharges this requirement. Vertices can have arbitrary degree, and triangles can overlap without restriction.

* **maximumMatching** returns a maximum-weight simple triangle-free 2-matching. A vertex may have degree zero, one or two.
* **maximumFactor** returns a maximum-weight triangle-free 2-factor if one exists. It returns **none** if and only if there is no such factor.

The graph and its input encoding are described in [Graph](TriangleFree/Graph.lean). Number the vertices and edges, then put the smaller endpoint first in each edge. Injectivity excludes parallel edges. A Boolean word picks a subset of the edges. Any three mutually adjacent vertices in increasing order witness exactly the forbidden triple in the definition of feasibility. This includes graphs with isolated vertices and the empty graph.

For the precise reductions, read [Graph.fixed_budget](TriangleFree/FixedBudget.lean), [Graph.build_exact](TriangleFree/Construct.lean), [Graph.binary_reduction](TriangleFree/ExactOptimization.lean) and [Graph.oracle_time](TriangleFree/QueryTime.lean) in that order. To run the checks, use the [reproduction instructions](BUILD.md). The regression tests include triangles sharing an edge, visible components on 13 and 14 vertices, negative rationals, prefix decoding, infeasibility and the empty graph.

### The cone theorem

Let $\mathcal M$ denote all the matchings above. For every $M\in\mathcal M$ and every $k\ge462$, Lean proves the profile test and the two equalities over the rationals
$$
C_k(M)=C_k^{\rm profile}(M)
=\operatorname{cone}\{X-M:X\in\mathcal M\}.
$$
The systems include the elementary rows tight at $M$. The algorithm builds the first system. The proof of equality uses a comparison with an optimum, but no optimum, list of matchings or comparison witness is required to build the LP.

For each feasible incumbent, `Graph.Conditions` requires two proofs.

1. Every feasible word has an extension to a binary family with a fixed lift of the incumbent. Every indecomposable difference from this lift projects to an admissible direction. [Splitting](TriangleFree/Splitting.lean) derives the forward inclusion for the entire cone.
2. Suppose $M$ maximizes a nonnegative objective. If every edge occurs in some optimum and every vertex is slack in some optimum, the objective must be nonpositive on all projected directions. The optima witnessing these properties may differ. [Support](TriangleFree/Support.lean), [Graph](TriangleFree/Graph.lean) and [Deletion](TriangleFree/Deletion.lean) reduce the general implication to this case. [Separation](TriangleFree/Separation.lean) proves rational cone membership by eliminating the objective coordinates.

The [four tests](TriangleFree/StarSystem.lean) check stars, signs, visible triangle structure and the conditions on completed components. For every incumbent and transcript, `allow_iff_four` proves that these are precisely the requirements of the admission predicate. Legality additionally requires coherence.

### Why there are at most two odd vertices

A visible triangle has all its edges in the union of the incumbent and the other matching. Group visible triangles by shared edges. A component uses precisely the edges of its triangles. The degree $d_x$ in its simple graph counts a common edge once, while $a_x$ counts it twice. Put $o_x=a_x\bmod 2$. The [two-odd-vertex theorem](TriangleFree/EarTwo.lean) holds for each pair of feasible words admitting only trivial degree-preserving splits. [Rigidity](TriangleFree/DoubleRigid.lean) follows from indecomposability in the lifted family.

Suppose at least four vertices are odd. Write $s$ for the component order and $e$ for its simple edge count. Starting with any triangle, one can add vertices along shared edges, gaining at least two edges per vertex. Thus $e\ge2s-3$. Each charge $4-d_x-o_x$ is nonnegative and covers the common edges incident to $x$. Its total is $4s-2e-\sum_x o_x\le2$.

* At $e=2s-3$, the last vertex outside any chosen starting triangle has degree two. Such a vertex costs at least one unit. If it costs only one, it has a common edge and the other endpoint also costs at least one. Hence some triangle already costs at least two. Restarting there gives another positive charge outside it, a contradiction. Four odd vertices guarantee that an outside vertex exists. See [the seed argument](TriangleFree/VisibleEarCost.lean).
* Consequently $e=2s-2$, [every charge vanishes](TriangleFree/VisibleEarDense.lean), there are no common edges and the minimum degree is three. Each triangle after the first adds at most two new edges. Hence the number $q$ of triangles is at least $s-1$. Since $3q>2e-s$, [double counting](TriangleFree/EarDouble.lean) gives a vertex incident with at least as many triangles as neighbors. Each edge belongs to at most two triangles by [the twin argument](TriangleFree/VisibleSpine.lean). Thus the neighbors induce a 2-regular graph on three or four vertices. The hub and its neighbors already have $2s'-2$ edges on $s'$ vertices. Growing further would leave a final vertex of degree at most two. [This closes the wheel](TriangleFree/EarGeometry.lean).
* Only $K_4$ and the wheel with four rim vertices remain. For each permissible coloring, [a rim reflection](TriangleFree/EarWheel.lean) preserves both colored degrees at every vertex and changes a color. The finite checks on six and eight bits use [kernel reduction](TriangleFree/EarWheelTest.lean). The [transfer proof](TriangleFree/EarTransferPerm.lean) keeps every exterior edge fixed and rules out new monochromatic triangles. A degree-three rim vertex excludes total reversal. This contradicts rigidity.

The [13-vertex bound](TriangleFree/VisibleThirteen.lean) follows by taking a longest square path through the seed triangle. A triangle introducing another vertex extends the path or forces a component on at most seven vertices. A square path on fourteen vertices contradicts rigidity.

### Comparing the books

The main issue in the reverse inclusion was compatibility when several triangles contain the same edge. Such triangles form a book. A local estimate on the total change in a book need not pay for a selected subset of trails. Moreover two readers may know different parts of the graph. The proof links their choices as follows.

1. [Fix the turns along the path](TriangleFree/MarkChain.lean). Edges removed at different cuts are disjoint, even if they use the same vertices. The [allocation](TriangleFree/MarkAssign.lean) respects marked partners and [leaf protection](TriangleFree/MarkLeaf.lean) is simultaneous. Retaining those choices while protecting the terminal triangles gives one rule held along the assembly.
2. [Check every tree edge](TriangleFree/FoldComplete.lean). If the edge occurs in either word, first test for incoming red compensation. In its absence, an edge newly present with empty routed set and empty endpoint fans is the blue case. All other present edges use the ordinary proof. If absent from both words, split on the same emptiness condition. These five branches yield the evidence required by [the tree gate](TriangleFree/FoldPlayable.lean). This includes the projected endpoint and trail conditions for the actual turns. The [affine estimate](TriangleFree/MarkCreditOffer.lean) handles selected groups before summing their costs.
3. [Combine all gates of one step](TriangleFree/FoldCheck.lean). Reassignments reverse by agreement on partner data in the common record. [Compensating transfers](TriangleFree/DarkJoint.lean) reverse on the same two completed readings. The physical and hub conditions are checked for the same routing. The [induction](TriangleFree/FoldChain.lean) transports the resulting data along the original cuts, keeping the reference assignment and the terminal copy. [The comparison](TriangleFree/FoldExact.lean) applies this to a ready priced family at each critical objective. This proves the reverse inclusion without any restriction on the family of input triangles.

The [comparison proof](COMPARISON.md) uses a single
[affine estimate](BookCredits.md) for all changes at a book.
A charge sent from one book to another is tied to a single edge.
When that edge changes in the sender, the book can deduct the charge.
When it changes in the receiver, a chord is present and the tree edge
is absent, so the charge can be paid. This allows different groupings
of trails on the two sides. The [observation bound](QueryBudget.md)
explains why only a bounded part of the graph needs to be read.

### From the cone to two algorithms

Start at the empty word $M$. Write $s_i=1-2M_i$. [The first LP](TriangleFree/LpRows.lean) maximizes $w\cdot y$ on the lifted cone with $s\cdot y=1$. The projected section is the convex hull of $(X-M)/|X\triangle M|$ over $X\ne M$. It can be empty, and otherwise its optimum is attained, even if the lift has unbounded auxiliary coordinates. [The proof](TriangleFree/CountedOracle.lean) ensures every optimization request at a feasible incumbent has a specified reply.

An empty section or a nonpositive maximum certifies optimality. For a positive maximum, fix its value, try setting each coordinate to zero and keep every feasible restriction. In a convex decomposition all summands have the same weak sign at each coordinate. Every positive summand therefore vanishes on the retained zeros. If one also vanished on a rejected coordinate, its normalized ray would have passed that earlier test. Thus all positive summands prescribe the same change. [Flipping the remaining bits](TriangleFree/Recovery.lean) recovers a feasible word maximizing the gain per changed bit. [The gap argument](#number-of-rounds) bounds the number of iterations without a bound on the weight magnitudes.

For a factor, [add](TriangleFree/Factor.lean) $2(1+\sum_i |w_i|)$ per selected edge. One extra edge dominates the entire possible variation of the original objective. A factor has $n$ edges and every matching with $n$ edges saturates every vertex. All factors receive the same bonus. The [final degree check](TriangleFree/ConstructFactor.lean) therefore detects infeasibility and preserves optimality under the original weights.

### Number of rounds

The bound depends only on the number of edges. For $m=0$ no round is necessary. For $m>0$ the budget is

$$
T=m^2\min\{2m,4(\lfloor\log_2 m\rfloor+1)\}.
$$

Fix an optimum $X$. Every improving move earns at least the current gap divided by $m$. Summing this inequality over a block of $m$ rounds shows that the gap at least halves. Suppose it is still positive after $k=T/m$ blocks. The first $k$ sampled gaps, taken at the starts of the blocks, have distinct subset sums. Indeed each gap is larger than the sum of all later sampled gaps. In coordinate $e$ the vectors $X-M$ have either zero or one fixed sign, so their subset sums take at most $k+1$ values there. Thus $2^k\le(k+1)^m$, contradicting the choice of $k$.

The proof is in [Gap](TriangleFree/Gap.lean), [Digits](TriangleFree/Digits.lean), [Counting](TriangleFree/Counting.lean) and [Uniform](TriangleFree/Uniform.lean). The alternative theorem `run_best` uses the binary encoding length of the objective. Neither proof presupposes a known optimum as algorithm input.

### Size of the reduction

Let $B$ be the sum of the signed binary lengths of the input rationals as in [weightBits](TriangleFree/Gap.lean), $N=n+m+B+1$, and $T=m^2\min\{2m,4(\lfloor\log_2 m\rfloor+1)\}$ for $m>0$, with $T=0$ otherwise. Both algorithms fix $k=462$. [TraceBound](TriangleFree/BinaryTrace.lean) and [the sharper call and reply counts](TriangleFree/CountedOutput.lean) apply separately to each run, including failed trials. Both use the **original** $B$.

| Quantity | Upper bound |
| --- | --- |
| [Normalized requests](TriangleFree/CountedSections.lean) | $T$ |
| [All LP requests](TriangleFree/Construct.lean) | $(m+1)T$ |
| [Bits sent](TriangleFree/LpStream.lean) | $144(11+\lfloor\log_2 k\rfloor)26244^{2k}N^{10k+6}$ |
| [Bits returned](TriangleFree/CountedOutput.lean) | $40N^4$ |
| [Selected construction tests and comparisons](TriangleFree/InspectTrace.lean) | $(m+1)T$ times the explicit polynomial **buildBudget** in that file |

An LP has unrestricted rational variables and weak upper bounds. The [request code](TriangleFree/LpEncode.lean) carries two unary dimensions and all entries of the matrix, right-hand side and objective. Each [rational](TriangleFree/DigitsCode.lean) has a sign and two delimited binary magnitudes. Decoding consumes exactly the encoded prefix. A leading bit selects maximization or feasibility. Optimization returns infeasibility or an exact value. Feasibility returns one bit. [The service proof](TriangleFree/BinaryOracle.lean) checks both directions of this interface. The [replay theorem](TriangleFree/Reduction.lean) also gives the result and rational payload bounds under correct replies only on the visited requests. The machine uses the [rational feasibility algorithm](LP_GUIDE.md) to implement the needed decisions.

### Polynomial time

The LP request bound above has degree $4626$ at the fixed budget. It
measures communication in the reduction. The [machine proof](MACHINE.md)
also accounts for constructing the matrices, solving the systems and
writing the result. In particular the matrix can be constructed without
finding an optimal matching first.

* Each [answer](TriangleFree/IndexStars.lean) contains two sets of at most two edges, two bits and eight ternary tags. There are at most $A=4\cdot 3^8(m+1)^4$ answers. Generate subsets of at most $k$ vertex-answer pairs by sublists of the specified lengths. [The counted recursion](TriangleFree/DigitsColumns.lean) visits at most $2(k+1)(nA+1)^k$ nodes including unsuccessful branches. Its lists have polynomial length, so copying even the full current lists at each node preserves polynomial time. There are at most $D=(nA+1)^k$ columns in the lift and $(2+2n)D+2m$ rows.
* Enumerate at most $n^3$ triangles. For each seed triangle start with the seed alone and perform [38 rounds](TriangleFree/InspectReach.lean). A round keeps every triangle in the original table that shares an edge with some triangle in the preceding table. This includes all previously reached triangles. Reject as soon as the final table spans more than 13 vertices. Otherwise the search is complete. Indeed, if a triangle were missing from its component, consider a shortest route to it. Its first 39 triangles have all been reached and use at least $3+2\cdot38=79$ different pairs of vertices, since a shared edge between nonconsecutive triangles would give a shortcut. Thirteen vertices have only 78 pairs. The [candidate count](TriangleFree/InspectBounds.lean) follows by bounding each round by the square of the original table size. The [net check](TriangleFree/SurveyClosed.lean) sums the unique reports on covered components. It never searches over functions selecting reports. [FilterCounts](TriangleFree/FilterCounts.lean) and [InspectCounts](TriangleFree/InspectCounts.lean) bound the candidate families over all columns.

The machine already solves both optimization problems. The remaining
step for [strong separation](SEPARATION.md) is to choose a sequence
of integral objectives. A successful test supplies the inequality
itself. The determinant argument shows that continued failure certifies
membership, including when the polytope has smaller dimension.
