# Weighted triangle-free 2-matchings in Lean

## Release 74 · Exact optimization on arbitrary finite simple graphs

**[Graph.optimize_graph](TriangleFree/ExactOptimization.lean)** proves correctness of two algorithms for any numbered finite simple graph and any signed rational edge weights. The only parameter besides the input is a service for ordinary rational linear programming. Its [specification](TriangleFree/BinaryOracle.lean) mentions no graph. Vertices can have arbitrary degree, and triangles can overlap without restriction.

* **maximumMatching** returns a maximum-weight simple triangle-free 2-matching. A vertex may have degree zero, one or two.
* **maximumFactor** returns a maximum-weight triangle-free 2-factor if one exists. It returns **none** if and only if there is no such factor.

The graph and its input encoding are described in [Graph](TriangleFree/Graph.lean). Number the vertices and edges, then put the smaller endpoint first in each edge. Injectivity excludes parallel edges. A Boolean word picks a subset of the edges. Any three mutually adjacent vertices in increasing order witness exactly the forbidden triple in the definition of feasibility. This includes graphs with isolated vertices and the empty graph.

For the precise reductions, read [Graph.fixed_budget](TriangleFree/FixedBudget.lean), [Graph.build_exact](TriangleFree/Construct.lean), [Graph.binary_reduction](TriangleFree/ExactOptimization.lean) and [Graph.oracle_time](TriangleFree/QueryTime.lean) in that order. To run the checks, use the [reproduction instructions](#reproducing-the-proofs). The regression tests include triangles sharing an edge, an induced chain at the length cutoff, negative rationals, prefix decoding, infeasibility and the empty graph.

### What Lean checks

Let $\mathcal M$ denote all the matchings above. For every $M\in\mathcal M$ and every $k\ge3391$, Lean proves the profile test and the two equalities over the rationals
$$
C_k(M)=C_k^{\rm profile}(M)
=\operatorname{cone}\{X-M:X\in\mathcal M\}.
$$
The systems include the elementary rows tight at $M$. The algorithm builds the first system. The proof of equality uses a comparison with an optimum, but no optimum, list of matchings or comparison witness is required to build the LP.

The main issue in the reverse inclusion was compatibility when several triangles contain the same edge. Such triangles form a book. A local estimate on the total change in a book need not pay for a selected subset of trails. Moreover two readers may know different parts of the graph. The proof links their choices as follows.

1. [Fix the turns along the path](TriangleFree/MarkChain.lean). Edges removed at different cuts are disjoint, even if they use the same vertices. The [allocation](TriangleFree/MarkAssign.lean) respects marked partners and [leaf protection](TriangleFree/MarkLeaf.lean) is simultaneous. Retaining those choices while protecting the terminal triangles gives one rule held along the assembly.
2. [Check every tree edge](TriangleFree/FoldComplete.lean). If the edge occurs in either word, first test for incoming red compensation. In its absence, an edge newly present with empty routed set and empty endpoint fans is the blue case. All other present edges use the ordinary proof. If absent from both words, split on the same emptiness condition. These five branches yield the evidence required by [the tree gate](TriangleFree/FoldPlayable.lean). This includes the projected endpoint and trail conditions for the actual turns. The [affine estimate](TriangleFree/MarkCreditOffer.lean) handles selected groups before summing their costs.
3. [Combine all gates of one step](TriangleFree/FoldCheck.lean). Reassignments reverse by agreement on partner data in the common record. [Compensating transfers](TriangleFree/DarkJoint.lean) reverse on the same two completed readings. The physical and hub conditions are checked for the same routing. The [induction](TriangleFree/FoldChain.lean) transports the resulting data along the original cuts, keeping the reference assignment and the terminal copy. [The comparison](TriangleFree/FoldExact.lean) applies this to a ready priced family at each critical objective. This proves the reverse inclusion without any restriction on the family of input triangles.

The [hand comparison](COMPARISON.md) explains the ideas behind this proof. The Lean proof stands independently of the hand case analyses and all finite Python checks.

### From the cone to two algorithms

Start at the empty word $M$. Write $s_i=1-2M_i$. [The first LP](TriangleFree/LpRows.lean) maximizes $w\cdot y$ on the lifted cone with $s\cdot y=1$. The projected section is the convex hull of $(X-M)/|X\triangle M|$ over $X\ne M$. It can be empty, and otherwise its optimum is attained, even if the lift has unbounded auxiliary coordinates. [The proof](TriangleFree/CountedOracle.lean) ensures every optimization request at a feasible incumbent has a specified reply.

An empty section or a nonpositive maximum certifies optimality. For a positive maximum, fix its value, try setting each coordinate to zero and keep every feasible restriction. In a convex decomposition all summands have the same weak sign at each coordinate. Every positive summand therefore vanishes on the retained zeros. If one also vanished on a rejected coordinate, its normalized ray would have passed that earlier test. Thus all positive summands prescribe the same change. [Flipping the remaining bits](TriangleFree/Recovery.lean) recovers a feasible word maximizing the gain per changed bit. [The gap argument](#number-of-rounds) bounds the number of iterations without a bound on the weight magnitudes.

For a factor, [add](TriangleFree/Factor.lean) $2(1+\sum_i |w_i|)$ per selected edge. One extra edge dominates the entire possible variation of the original objective. A factor has $n$ edges and every matching with $n$ edges saturates every vertex. All factors receive the same bonus. The [final degree check](TriangleFree/ConstructFactor.lean) therefore detects infeasibility and preserves optimality under the original weights.

### Size of the reduction

Let $B$ be the sum of the signed binary lengths of the input rationals as in [weightBits](TriangleFree/Gap.lean), $N=n+m+B+1$, and $T=m^2\min\{2m,4(\lfloor\log_2 m\rfloor+1)\}$ for $m>0$, with $T=0$ otherwise. Both algorithms fix $k=3391$. [TraceBound](TriangleFree/BinaryTrace.lean) and [the sharper call and reply counts](TriangleFree/CountedOutput.lean) apply separately to each run, including failed trials. Both use the **original** $B$.

| Quantity | Upper bound |
| --- | --- |
| [Normalized requests](TriangleFree/CountedSections.lean) | $T$ |
| [All LP requests](TriangleFree/Construct.lean) | $(m+1)T$ |
| [Bits sent](TriangleFree/LpStream.lean) | $144(11+\lfloor\log_2 k\rfloor)26244^{2k}N^{10k+6}$ |
| [Bits returned](TriangleFree/CountedOutput.lean) | $40N^4$ |
| [Selected construction tests and comparisons](TriangleFree/InspectTrace.lean) | $(m+1)T$ times the explicit polynomial **buildBudget** in that file |

An LP has unrestricted rational variables and weak upper bounds. The [request code](TriangleFree/LpEncode.lean) carries two unary dimensions and all entries of the matrix, right-hand side and objective. Each [rational](TriangleFree/DigitsCode.lean) has a sign and two delimited binary magnitudes. Decoding consumes exactly the encoded prefix. A leading bit selects maximization or feasibility. Optimization returns infeasibility or an exact value. Feasibility returns one bit. [The service proof](TriangleFree/BinaryOracle.lean) checks both directions of this interface. The [replay theorem](TriangleFree/Reduction.lean) also gives the result and rational payload bounds under correct replies only on the visited requests. A classical existence proof shows consistency of the interface. It supplies no efficient implementation.

### Polynomial time and the verification boundary

Here is the remaining bit-model argument. Give explicit vertex, edge and weight tables. Entries of the endpoint and weight functions are read from these tables. Fix $k$ independently of the input. All loops below have polynomial bounds in $N$.

* Each [answer](TriangleFree/IndexStars.lean) contains two sets of at most two edges, two bits and eight ternary tags. There are at most $A=4\cdot 3^8(m+1)^4$ answers. Generate subsets of at most $k$ vertex-answer pairs by sublists of the specified lengths. [The counted recursion](TriangleFree/DigitsColumns.lean) visits at most $2(k+1)(nA+1)^k$ nodes including unsuccessful branches. Its lists have polynomial length, so copying even the full current lists at each node preserves polynomial time. There are at most $D=(nA+1)^k$ columns in the lift and $(2+2n)D+2m$ rows.
* [The executable screen](TriangleFree/SurveyScreen.lean) scans the supplied transcript. It checks consistency, stars, signs and pairs using bounded entries and vertex or edge loops. [Split masks](TriangleFree/FilterRigid.lean) range over at most $k^2$ internal edges and at most $4k$ edges at a feasible incumbent. There are at most $2^{4k}$ masks on a run. Enumerating all of them is a constant for fixed $k$. Each mask requires only degree and triangle tests and scans of the two words.
* Enumerate at most $n^3$ triangles. Check the tip cap before extending induced chains up to length 20. After that test there are at most three second triangles per seed and at most two continuations per extension. For [component queries](TriangleFree/InspectBounds.lean) there are 18 rounds of scans of pairs of triangles per seed. The [net check](TriangleFree/SurveyClosed.lean) sums the unique reports on covered components. It never searches over functions selecting reports. [FilterCounts](TriangleFree/FilterCounts.lean) and [InspectCounts](TriangleFree/InspectCounts.lean) bound the candidate families over all columns.
* [Tabulate the matrix](TriangleFree/IndexVector.lean) once per incumbent. Each auxiliary row uses at most $A+1$ signed contributions. [Partial sums](TriangleFree/IndexWork.lean) are integral with magnitude at most $A+1$. The finished lifted entries have magnitude at most $k$. Each contribution needs only an equality test of bounded cell labels and arithmetic on these integers. The elementary rows, lock rows and trial rows are direct coordinate tests. A finite set can always be stored as a list, with membership by scanning and deduplication by pairwise comparisons. All these operations are polynomial on the stated sizes. Fresh tabulation per request also satisfies the displayed bound.
* [The value bounds](TriangleFree/DigitsReply.lean) use an attained word difference divided by its Hamming distance. Products of input denominators have at most $B+1$ bits, which bounds the common denominator for all partial sums of the input weights. Sums of magnitudes add at most a logarithmic factor in the number of terms to their bit length. [The factor bound](TriangleFree/DigitsFactor.lean) accounts for the bonus with the original denominator. Exact integer arithmetic, rational reduction and prefix coding on these operands take polynomial time. Each update stores its word as a fresh vector, so reading an incumbent never recursively replays its history.
* Use Khachiyan's theorem for exact rational LP, for instance Schrijver, *Theory of Linear and Integer Programming*, Theorem 13.4. The rows have precisely the required rational form. Minimizing the negative objective gives the maximum, and zero objective suffices for feasibility. Infeasibility and finite optimal values are the only cases needed here. Unary dimensions and delimited entries convert in polynomial time. If the LP routine takes at most $a(L+1)^d$ steps on $L$ bits and $P$ bounds the total request bits, [Graph.oracle_time](TriangleFree/QueryTime.lean) gives at most $2(m+1)m^3a(P+1)^d$ steps inside that routine. The total running time is therefore polynomial for the fixed budget.

Lean proves the graph statements, the effective reduction, the exact encoding identities, the displayed bounds and the composition with a supplied time bound. The elementary implementation costs in the preceding argument and the polynomial-time LP theorem are external. There is no machine-verified general LP solver or instruction-by-instruction runtime analysis here. The degree $33916$ of the request bound illustrates why the dense construction serves as a complexity proof and would be impractical to run on ordinary instances.

## Earlier milestones

The following dated notes record the state at each release. The general comparison and the LP reduction above supersede the open obligations in those notes.


## Release 73 · Surviving gates and the remaining book conditions

### A theorem for every incumbent

Let $\mathcal M$ denote all triangle-free simple 2-matchings in a finite simple graph $G$, allowing unsaturated vertices. Suppose distinct triangles share no edge. For all $M\in\mathcal M$ and all $k\ge3391$, [Graph.exact_of_disjoint_pages](TriangleFree/TurnOutcome.lean) proves
$$
  C_k(M)=C_k^{\mathrm{profile}}(M)
        =\operatorname{cone}_{\mathbb Q}\{X-M:X\in\mathcal M\}.
$$
Here $C_k$ and $C_k^{\mathrm{profile}}$ are the projected cones of the [screened](TriangleFree/StarSystem.lean) and [degree-profile](TriangleFree/ScenarioMatrix.lean) systems. The theorem includes [ProfileTest](TriangleFree/ScenarioOutcome.lean). The budget is unchanged.

The more useful conclusion for arbitrary graphs concerns a **single objective**. If the screened cone fails, [Violation.overlap](TriangleFree/TurnOutcome.lean) produces one critical objective $w$. For this same $w$, every nonempty ready priced family contains two triangles sharing an edge, and no such family has the [required data on its removed books](TriangleFree/TurnPlan.lean). At least one eligible family exists by [Critical.forest](TriangleFree/ShiftCritical.lean). Even in a graph with overlapping triangles, one eligible family of edge-disjoint triangles suffices to rule out a violation at that objective.

### Proof

1. **Orient from the common information.** A completed reader recovers the [same component edges and answers](TriangleFree/TurnViewKeys.lean) as the common record at each center. Fix a [rule](TriangleFree/TurnRule.lean) pairing disjoint, opposite changes at their common vertex inside a component. The component has at most two odd vertices, and the screen fixes its [required net](TriangleFree/TurnNet.lean). An [auxiliary row](TriangleFree/WireTurnMatrix.lean) balances the columns. The resulting signs can be reversed together to give the prescribed net. Fix one realization per component and complete the remaining [turns at the star](TriangleFree/TurnMotion.lean). Agreement uses the identical component data, even if the readers saw different parts of the rest of the graph.
2. **Protect all surviving triangles.** A visible retained triangle has both an old-only and a new-only edge. Pair such edges at their common vertex. Distinct retained triangles are edge-disjoint even in the original numbering. [The selection](TriangleFree/TurnRetainPath.lean) simultaneously protects every retained triangle and can preserve prescriptions confined to the removed edges. The rule is fixed before a record is read. A [slot placement](TriangleFree/TurnSlots.lean) uses only common data and the two reference bits.
3. **Pay every required trail selection.** At a retained triangle, internal turns give each changed edge at most one successor and one predecessor. The [trail components](TriangleFree/TurnPath.lean) have either a unique start and finish or neither. Closed components contribute zero net. A selected set of components takes both changes at the protected pair or neither, so at least one of the two edges stays absent. An invisible triangle already has an edge absent from both words. [Hybrid loads](TriangleFree/TurnTrackPortsBase.lean) agree with the selected edge changes at each vertex. [The six positions](TriangleFree/TurnPagePayment.lean) therefore pay the assigned change of the original edge weights. [An ordinary edge](TriangleFree/TurnSingle.lean) uses one trail, stationary if unchanged.
4. **Install the surviving gates.** [The copy inside the full assembly](TriangleFree/TurnCopy.lean) preserves cells, bits, locations, sites and coefficients under every cut. [Local validity and flow](TriangleFree/TurnInstalled.lean) hold there independently of the values supplied on the other gates. Let $E_s$ be the image of the surviving edges, $X_v,Y_v$ the old and reported first-copy stars, and $z_v(e)$ the oriented sign at the ordinary position of $e$. At $v$ let $P_s(v)$ be the physical positions wired to surviving gates, with signals $u_j$ and reference bits $a_j$. [Summing over the terminal partition](TriangleFree/TurnBlockSum.lean) gives
$$
 \sum_{j\in P_s(v)}u_j=\sum_{e\in E_s} z_v(e),\qquad
 \sum_{j\in P_s(v)}(1-2a_j)|u_j|
   =\sum_{e\in E_s}(Y_v(e)-X_v(e)).
$$
The [pin injection](TriangleFree/TurnCopyPin.lean) counts each occurrence exactly once. Subtracting these identities gives the [equivalence of the physical conditions](TriangleFree/TurnCombine.lean) with the same tests restricted to the remaining pins and $E\setminus E_s$. The [second copy and slack wires](TriangleFree/TurnAuxChecked.lean) are discharged separately. Thus [install_checked](TriangleFree/TurnChecked.lean) converts the reduced hypotheses to full routing.
5. **Apply the comparison.** With disjoint prescribed triangles, the [identity copy](TriangleFree/TurnStop.lean) leaves no book gate and no removed edge. Both residual sums are empty. In general [one successful choice](TriangleFree/TurnOutcome.lean) per critical objective suffices. The resulting comparison makes the expected gain nonpositive for every sound law, contradicting a positive witness. The verified projection implication gives the profile equality.

### Open part of L66

For an overlapping priced family, construct one path, its assembly, a protecting turn rule and the [book data](TriangleFree/TurnReduced.lean). The remaining tests concern internal and exposed book wires, antisymmetric transfers, the two residual sums and unit bound, and local validity and flow on the book and hub gates. A terminal gate takes no transfer. [Whole-record payment](TriangleFree/WirePayment.lean) by itself does not establish the needed inequalities for the selected trails. In particular the [red](RedTransfer.md) and [blue](BlueTransfer.md) compensation must work simultaneously with the chosen turns. Lean uses classical choices in the orientation, grouping and placement proofs. No running-time claim follows from these choices.

The following sections record earlier releases at the time they were written.

## Release 72 · Wiring and payment on a common record

### One system for every tie

Fix a feasible incumbent $M$, an objective $w$, a priced family of prescribed triangles and a replacement path. The path may revisit the same vertices arbitrarily often. The [assembly theorem](TriangleFree/WireAssembly.lean) builds an open network $D$, a reference assignment $Z$ and a [layout](TriangleFree/WireLayout.lean) with query sites and edge coefficients. It names every occurrence of each vertex separately.

* At a replacement the [book gates](TriangleFree/WireGate.lean) send parity bits to the hubs. Their leaf slots retain the individual tip counts, even with either order of the two labeled positions. [Taking the next step](TriangleFree/WireGateStep.lean) keeps the optimum. The [last stage](TriangleFree/WireSeparate.lean) uses one six-slot gate per remaining prescribed triangle and one equality gate per remaining ordinary edge.
* [Decoding](TriangleFree/WireDecode.lean) recovers a terminal word and actual book choices of the same score and loads. It works even before imposing capacity. With capacity, the terminal optimum gives the upper bound. In the other direction, every original feasible word lifts to this same network with the original degree vector and at least the original value.
* Add [a second copy and slack](TriangleFree/WireDouble.lean), then [degree-two constraints](TriangleFree/WireClose.lean). A competitor can choose its own second copy. Removing those gates still leaves a feasible capacity bound on the first copy. [Padding](TriangleFree/WireCompile.lean) preserves the exchange property and the score. Thus [PricedForest.compiled](TriangleFree/WireEnd.lean) gives optimum $w(M)$ on the actual finite wired system.
* [Critical.wired](TriangleFree/WireOptimum.lean) fixes one such system for each critical objective. Each tie lifts to a wired optimum and the [mirror ports](TriangleFree/WireMirrorRead.lean) recover its original bits. This is an injection. Decoding an arbitrary optimum gives a terminal solution with book choices. No converse bijection with original matchings is claimed.

### The payment bound

Let $c_{ie}$ be the fixed coefficient of original edge $e$ at gate $i$. Use [one fixed partner](TriangleFree/WireTreePrice.lean) to account for each chord and [transfers](TriangleFree/WireTreeReassign.lean) to change its assignment. An injective cut preserves both endpoints of every remaining edge. Extending its coefficients by zero and adding the removed ones gives $\sum_i c_{ie}=w_e$ by induction. Every nonzero coefficient touches a queried vertex, and the query sets satisfy $5|B_i|+|C_i|\le10$ even at unbounded degree.

For an admissible common record $z$, let $N$ be its reported first-copy word. If $x_i$ is a completed restriction at $i$, put
$$
 b_i(x_i)=\sum_e c_{ie}\bigl(\operatorname{bit}(N_{x_i,e})-\operatorname{bit}(M_e)\bigr)+\sum_j t_{ij}(x_i).
$$
[The chord choice](TriangleFree/WireTreePoint.lean) reads just the relevant neighborhoods. [The transfers](TriangleFree/WireReport.lean) satisfy $t_{ij}(x_i)=-t_{ji}(x_j)$ on every pair of completed restrictions. Each bill is unchanged upon replacing $x_i$ by $z$. One [simultaneous assignment](TriangleFree/WirePayment.lean) $Y$ has the reported degree vector and a valid closed lift. For every set $I$ of gates with completed restrictions,
$$
 0\le F_i(Y_i)-F_i(Z_i)-b_i(x_i)\quad(i\in I),\qquad
 \sum_{i\in I}\bigl(F_i(Y_i)-F_i(Z_i)-b_i(x_i)\bigr)\le w(M)-w(N).
$$
Indeed, the construction pays every bill at $z$ simultaneously, even where an individual chart has yet to complete. The bills at $z$ sum to $w(N)-w(M)$. The assignment earns at most $w(M)$, while the reference earns exactly $w(M)$. [Subtracting](TriangleFree/WireTight.lean) gives the bound for all gates, and each summand is nonnegative. Every available bill is therefore exact when $N$ ties $M$.

### What remains for L66

The assignment $Y$ may depend on the common record. A gate needs a witness determined by its own chart that pays for **every required subcollection of trails**. Whole-record payment does not supply this. The reassignment rule above is one valid choice for whole changes. It may have to be changed for the subcollection inequalities.

Lean already proves that [compatible prescribed turns extend at a vertex](TriangleFree/WireStarTurn.lean). For either initial slot order, [one placement](TriangleFree/WireHybrid.lean) carries the correct signed sum and preserves each group's load for every selection of trails respecting its internal turns. [Retained triangles](TriangleFree/WireTriPay.lean) have the required payment given a protected turn and individual trail checks. There are also local results for [ordinary edges](TriangleFree/WireEdgeLocal.lean), [physical sites](TriangleFree/WireCloseLocal.lean) and [priced hub slots](TriangleFree/WireCloseLocalEmbed.lean).

[Routing](TriangleFree/WireRoute.lean) leaves three choices, the reader for each first-copy pin, the signed signals, and the pairwise transfers. [Checked](TriangleFree/WireRouteVerify.lean) states exactly what to prove. [Compilation](TriangleFree/WireCompileAligned.lean) turns those witnesses into uniform charts. By [exact_of_one_routing](TriangleFree/WireOutcome.lean) **one successful assembly per critical objective suffices** for both projected cone equalities at $k\ge3391$. A stronger hypothesis supplying witnesses on every assembly implies [PointwiseBooks](TriangleFree/ReadOutcome.lean). Neither existence statement is assumed in the wired optimum or payment results above.

The following sections describe earlier releases at the time they were written.

## Release 71 · Replacing all overlaps and comparing the resulting gates

### What is proved in Lean

For any ready valued stage with an overlap, [Stage.can_replace](TriangleFree/BookReduction.lean) discharges the replacement hypothesis of the earlier induction. The proof uses the prices of Release 70. It works in the presence of occupancies left by earlier steps. In particular it allows many steps sharing vertices.

* For each selected chord, [choose a missing partner](TriangleFree/ForwardChoice.lean) with at most one selected leaf spoke at either endpoint. At a book with parity bit one and two spokes on one side, [move a lone spoke](TriangleFree/ForwardLocal.lean) across and clear the bit. This preserves both hub parities and the separate tip counts. No chord was assigned to this overloaded book. There is at least one routed chord there, which supplies the half-budget allowance for the move. Summing [one charge per chord](TriangleFree/ForwardSum.lean) and the [edge identities](TriangleFree/ForwardWeight.lean) gives [a simultaneous representation](TriangleFree/ForwardTheorem.lean) with all removed-edge loads unchanged and no loss of value.
* For the reverse bound the [actual occupied slots and spokes](TriangleFree/BookTickets.lean) give the arguments of the earlier upper theorem. [Legal.upper](TriangleFree/BookOutput.lean) bounds every legal selection and exterior solution. [Cutting the graph](TriangleFree/BookReplacement.lean) now preserves the optimum and strictly decreases the number of prescribed pages.
* [Each book](TriangleFree/CollectToll.lean) is represented by a graph with vertex and triangle penalties. Take the product and [combine the bits at a hub](TriangleFree/CollectHub.lean) using parity and a fresh equal pair. This realizes every allowed occupancy in $\{0,1,2\}$ of the specified parity. The resulting [valuation](TriangleFree/CollectBooks.lean) can be used again in the induction. [BookPath](TriangleFree/BookReduction.lean) retains the cuts and prices through termination. At any critical objective [book_terminal](TriangleFree/BookTerminal.lean) gives one final stage with edge-disjoint prescribed triangles, the same optimum, and an injection back to the original edges which works for every tied solution.
* At an optimum a [selected chord](TriangleFree/ReferenceChord.lean) has exactly one selected partner. A [missing shared edge](TriangleFree/ReferenceCase.lean) with a nonempty book has a square of two complete tips. [The terminal valuation](TriangleFree/CompareTable.lean) projects the two hub parities and keeps the individual leaf slots. [The gain bound](TriangleFree/CompareTerminal.lean) compares any suitable hybrid to the exact reference optimum, even if a prescribed page is filled. [The trail estimate](TriangleFree/CompareTrails.lean) takes an additive bound on each collection with distinct sources and distinct targets and yields the required payment for every laminar family.
* A vertex sees at most two incident visible components, of at most 57 vertices each. After including the vertex and its neighbors this costs [at most 113 questions](TriangleFree/ReadSize.lean). For a book take its two hubs and their at most eight neighbors. [The adaptive procedure](TriangleFree/ReadChart.lean) returns exactly the restriction to the resulting region of at most $d=1130$ vertices. It is [consistent at shared centers](TriangleFree/ReadJoint.lean). [Reading either endpoint](TriangleFree/ReadEdge.lean) gives the original marginal. [Paired transfers](TriangleFree/ReadObjective.lean) preserve the total objective, and [pairwise balance](TriangleFree/ComparePairs.lean) works even at gates of unbounded arity. Two readers following a conditioning record use at most $3d$ questions. One spare question for feasibility gives $3d+1=3391$.

### What the hand proof adds

The [pointwise construction](COMPARISON.md) joins the books, physical vertices, retained triangles and parity gates. The [visible turns](Visible.md) are chosen before the laminar grouping. [Red](RedTransfer.md) and [blue](BlueTransfer.md) transfers cover the loss on a chord at an overloaded book, with no common-side assumption on the reported matching. The [credits](VisibleAdditive.md) pay for each admissible collection of trails separately. The [query argument](QueryBudget.md) explains how readers agree even when there are many incident books. The [local obstruction](Barrier.md) rules out one attempt to avoid transfers using just the numerical book bounds.

In Lean, [ChartPlan](TriangleFree/ReadPlan.lean) specifies the finite wired system, signals and credits independently of the law. Its conditions concern one completed chart or two restrictions of a common admissible record of at most 2260 answers. [ReadConvert](TriangleFree/ReadConvert.lean) and [ReadWitness](TriangleFree/ReadWitness.lean) construct the readers, prove the total bound and supply the gate witnesses from these conditions. [PointwiseBooks.exact](TriangleFree/ReadOutcome.lean) proves both cone equalities **assuming** this pointwise construction. Release 72 above verifies the wiring and reduces the remaining conditions to routing on one assembly per critical objective. The finite checks do not replace this proof.

The sections below retain the successive mathematical reductions and give the build instructions.

## Release 70 · Prices and the upper bound for replacing a tree

**Theorem.** In every [ready stage with valuated occupancy and overlapping pages](TriangleFree/BookStage.lean), there is a single choice of a shared subtree, a trimmed tree $T$, a central edge $ab$, and prices satisfying the following upper bound. The choice precedes the choice of exterior solution and book bits. At the initial graph one can start with **any** shared edge of the priced family.

A page is a prescribed triangle. Use the deletion prices $z$, gains $D$, rebates $r$ and edge quantities $q$ of Release 69 below. In the connected component of shared edges, take $ab$ with positive rebate if there is one. Put $r=r_{ab}$. Write $a\in K$ for a vertex of a page and $a\in e$ for an endpoint. Set

$$D'_K=D_K+r[a\in K,\ b\notin K],\qquad Q_e=q_e+r[a\in e,\ b\notin e].$$

[Attach](TriangleFree/HubLeaves.lean) each eligible side from the shared subtree to an outside tip of one of its pages if $D'_K\le Q_e$ on every page of that side. The selected vertices induce a tree. The [pages on its edges](TriangleFree/HubCover.lean) are closed under edge sharing. They are either centered, with two tree edges and a chord, or leaves, with one tree edge and two private spokes to an outside tip. Deduct the central rebate at $a$ and each new edge rebate at its pendant vertex. For the resulting prices $t$ we have

$$B_T=W-\sum_{v\in T}t_v,\qquad Q_{ij}=2w_{ij}-t_i-t_j,\qquad 0<D'_K\le Q_e,\qquad D'_K+D'_J\le Q_e$$

for tree edges and distinct pages on the indicated edge. Here $B_T$ is the optimum with all hubs deleted and $W$ the original optimum at this stage. [The adjusted pair inequality](TriangleFree/AdjustPair.lean) is essential. On an edge $ai$ with both pages avoiding $b$, their sum increases by $2r$ while the budget increases by $r$. The proof [transfers the losses](TriangleFree/AdjustOutside.lean) to a problem reserving $b$. It also treats a page containing $a$ opposite the shared edge.

For a safe terminal path through $a$ avoiding $b$, the [central deduction](TriangleFree/RebateTheorem.lean) improves the old excess bound from zero to $-r$. The induction uses only $\rho_{ai}=\rho_{aj}=\rho_{ij}=z_a$, so it can remove leaves even when the remaining path description changes. It covers $i=j=a$. Together with the [assignment formula](TriangleFree/AssignCost.lean), this gives the [adjusted two-slot bound](TriangleFree/HubPair.lean). With no tree edges or centered chords present, a solution for two released slots at $i,j$ has value at most

$$B_T+\tfrac12\left(t_i+t_j-\sum_{e\in P_{ij}} Q_e\right).$$

One may have to add $D'_K$ if $ij$ is a tree edge and both spokes of its leaf page $K$ are actually present.

### The argument list and the aggregate inequality

Delete the tree edges and all edges of pages on them. A [book input](TriangleFree/BookInput.lean) lists ordinary free slots and selected leaf spokes. Let $h(s)$ denote the hub of argument $s$, and $f(s)$ its location, the hub itself for a free slot and the outside tip for a spoke. Use at most two free slots per hub, distinct occurrences for different spokes, and each spoke at most once. Outside the tree reserve one unit for each listed spoke at its tip. Inside the tree reserve both units except for the free slots. Let $X$ be any feasible exterior solution with these reservations and $F(X)$ its value including previous occupancy.

A free slot has price zero. A spoke has its original weight, with a possible bonus on $bx$ when $ax$ is absent, of at most

$$\max\{0,(w_{ax}-t_a/2)-(w_{bx}-t_b/2)-Q_{ab}/2\}.$$

Let $g_s$ be these argument prices. For each tree edge $e$ list the complete leaf pages $\mathcal C_e$ with both spokes present. The theorem permits smaller prices and additional prescribed pages on the same edge in the deduction. Take any book bits $p_e$ with $\#\{s:h(s)=v\}\equiv\sum_{e\ni v}p_e\pmod2$ at every vertex. There is no upper bound of two on the number of arguments at a hub. Then [BookInput.upper](TriangleFree/BookTheorem.lean) proves

$$F(X)+\sum_s g_s+\sum_{v\in T}t_v-\frac12\sum_s t_{h(s)}
+\sum_{e\in E(T)}p_e\left(\frac{Q_e}{2}-\sum_{K\in\mathcal C_e}D'_K\right)\le W.$$

**Proof.** The parity equations give an even number of arguments. Exchange against a fresh optimum with all hubs deleted and [peel off a pair](TriangleFree/ArgumentPeel.lean) at a time. Every omitted edge meets a deleted hub, so the omitted edges stay absent throughout. We get a pairing and exterior solutions $X_q$ for just their respective pairs such that $F(X)-B_T\le\sum_q(F(X_q)-B_T)$.

[Move](TriangleFree/BookTheorem.lean) every bonus-bearing spoke from $b$ to $a$ for restoration. Because its mate is absent and it is private to one page, these moves preserve distinctness and create no new complete page. [The path allowance](TriangleFree/HubMove.lean) increases by at most $t_a-\rho_{ab}=Q_{ab}/2+(t_a-t_b)/2$ per move. The increase of the actual spoke weight pays this much and the bonus. The proof permits both arguments to move. [Restoring the pair](TriangleFree/BookRestore.lean) makes both spokes ordinary edges while keeping all tip loads fixed. Apply the adjusted bound and return to the original hubs.

Let $\ell_e$ count the original pair paths traversing $e$. [Parity on the tree](TriangleFree/HubTraffic.lean) implies $\ell_e\equiv p_e\pmod 2$. Each correction requires both original spokes, so [different pairs charge distinct pages](TriangleFree/BookLabel.lean) on the same edge. The set $\mathcal U_e$ of corrections is contained in $\mathcal C_e$ and has size at most $\ell_e$. After summing, the excess over $W$ is bounded by the sum of

$$\tfrac12 Q_e(p_e-\ell_e)+\sum_{K\in\mathcal U_e}D'_K-p_e\sum_{K\in\mathcal C_e}D'_K.$$

Each term is [nonpositive](TriangleFree/HubCharges.lean). If $p_e=1$, then $\ell_e\ge1$ and the deductions cover the corrections. Otherwise pair the charged pages arbitrarily, allowing one singleton. They cost at most $Q_e\lceil|\mathcal U_e|/2\rceil\le Q_e\ell_e/2$. [Summation](TriangleFree/BookUpper.lean) finishes the proof.

### Exchange, representation and the square

[Graph.toll_valuation](TriangleFree/TollExchange.lean) proves exchange for the maximum over simple degree-at-most-two subgraphs with signed weights, nonnegative penalties for full triangles and nonnegative deductions for saturated vertices. The terminals record used degree with distinguishable slots, followed by any list of parity projections. Switch while prescribing the triangles full in neither input. Total edge multiplicities prevent a triangle full in only one input from becoming full twice. The output degrees lie between the input degrees and have the same sum, so the saturated-vertex deductions cannot increase in total. This permits subtracting the tip deduction before projection. In a book, adding the bonus to the weight of $bx$ and deducting it at saturation of $x$ gives exactly the lone-spoke bonus.

The [local forward inequality](TriangleFree/BookForward.lean) proves the numerical estimate for an ordinary book or a repaired overload under its stated selection and score hypotheses. Release 71 above supplies the simultaneous selections, representation and exchange encoding, and proves [CanReplace](TriangleFree/OccupyStage.lean).

The [short square proof](SQUARE_SHORT.md) uses exterior switching and induced cores of five or six vertices. Its [finite check](verify_short_square.py) searches 16,554 pairing and link cases. An [alternative proof](SQUARE.md) and [second check](verify_square.py) use 1,330 states of a closure under triangles. Both reductions are outside Lean. [RedSquare](TriangleFree/RedSquare.lean) proves that a three-star common-side clause gives singleton status and the opposite signs, and transfers the clause from the corresponding property of an actual pair. Adding that clause to the test and proving inclusion of true directions for the resulting system still require formal work.

## Release 69 · Deleting an arbitrary subtree

Fix a finite simple graph, signed rational edge weights and a prescribed family of triangles, called pages. Write $W$ for the optimum, including any finite occupancy score. For a vertex set $U$, let $B_U$ be the optimum after reserving both slots at every vertex of $U$. Put

$$z(U)=W-B_U,\qquad z_i=z(\{i\}),\qquad r_{ij}=z_i+z_j-z(\{i,j\}),\qquad q_{ij}=2w_{ij}-z(\{i,j\}).$$

The gain $D_K$ is the increase in $W$ when the prohibition of $K$ alone is dropped. An edge $e$ is eligible if $q_e>0$ and $D_K\le q_e$ for every page containing it. We require positive gain on each prescribed page and, for each vertex separately, an optimum with a free slot there. The abstract proof also uses the two reservation exchange laws `Exchange` and `EvenExchange`. [The specialization](TriangleFree/BranchStage.lean) supplies them on the original graph and at every ready stage with encoded occupancy. In particular every critical objective admits a single nonempty family for which the theorem applies to all subtrees. An arbitrary occupancy without exchange is outside this conclusion.

**Subtree Lemma.** Let $U$ be [connected in the eligible forest](TriangleFree/BranchConnected.lean). Give each eligible edge length $q_e+r_e$. For $i,j\in U$, write $d(i,j)$ for the sum of lengths on their path and put $L_{ij}=(z_i+z_j-d(i,j))/2$. A solution $X$ for $i,j$ has one of the reservations at each terminal released, or both at the same vertex if $i=j$. The following three conclusions hold [simultaneously](TriangleFree/BranchTheorem.lean).

1. The loss is $z(U)=\sum_{v\in U}z_v-\sum_{e\in E(U)}r_e$, with each eligible edge of the induced subgraph counted once.
2. If the path can be added without repeating an edge or completing a prescribed triangle, then $w(X)\le B_U+L_{ij}$.
3. If $ij$ is eligible, absent and completes a prescribed triangle $K$ upon insertion, then $w(X)\le B_U+L_{ij}+D_K$.

The internal quantity `rho` is the loss from reserving one slot at each terminal alone. [The distance identity](TriangleFree/BranchDistance.lean) identifies it with $L_{ij}$. [Path insertion](TriangleFree/BranchFill.lean) proves that safety is equivalent to the local test in the induction. In the single-edge case check absence and avoidance after insertion. In the two-edge case exclude a selected chord completing the prescribed page. A longer path has no additional test. The internal vertices had both slots reserved. The proof constructs the filled edge set, retaining the occupancy choice.

### Proof

Induct on the size of $U$. For a singleton, releasing both slots restores the full optimum. On two vertices the deletion formula is the definition of the rebate. Inserting a missing edge that completes $K$ gives an admissible solution with only that page relaxed, proving the third bound.

For a leaf $k$ with parent $p$ write $\lambda_k=z_k-r_{kp}$. Inserting $kp$ for a safe pair $k,j$ with $k\ne j$ leaves a safe pair $p,j$ in $U-k$. The [shift](TriangleFree/BranchMetric.lean) $L_{kj}=\lambda_k+L_{pj}-w_{kp}$ gives the bound $B_{U-k}-\lambda_k+L_{kj}$ before the deletion formula on $U$ is known. The repeated pair follows from nonnegativity of the rebate. For $j$ distinct from both $k,p$, [even without safety](TriangleFree/BranchChord.lean) the same bound holds with an extra $q_{kp}$. Indeed a page completed at the next insertion must contain $kp$.

Take two different leaves $i,j$ when $|U|>2$. Let $e,f$ be their incident edges. Compare optima deleting $U-i,U-j$ with optima deleting $U,U-\{i,j\}$ by exchange in both directions. Each direction either produces the other pair of deletion patterns or two solutions for $i,j$. In the split case **at most one output can contain the edge $ij$**. It is absent from one input and its multiplicity at a deleted vertex is preserved. Thus one solution is safe and the other costs at most one extra $q_e$. Induction gives $B_{U-i}-\lambda_i=B_{U-j}-\lambda_j=B_{U-\{i,j\}}-\lambda_i-\lambda_j$. Since

$$2L_{ij}+q_e+q_f\le \lambda_i+\lambda_j,\qquad q_f>0,$$

the split total is strictly below $B_{U-i}+B_{U-j}$. [The two exchanges](TriangleFree/BranchPriceBase.lean) force $B_U+B_{U-\{i,j\}}=B_{U-i}+B_{U-j}$. This proves [the leaf identity](TriangleFree/BranchPrice.lean) $B_{U-i}=B_U+\lambda_i$, also when both leaf edges are tied. [Summation](TriangleFree/BranchPriceSum.lean) proves the deletion formula.

Write $E(X;i,j)=w(X)-B_U-L_{ij}$. Suppose one of the two bounds fails. Exchange $X$ against an optimum deleting $U-k$ for a leaf $k$ distinct from the terminals. If the terminals stay together, all ordinary incidences at them are unchanged, so [the same safety or violation witness](TriangleFree/BranchTransfer.lean) survives on $U-k$, contradicting induction. Otherwise we get pairs $i,k$ and $j,k$ with the respective joining edges absent. Their excesses satisfy

$$E(X;i,j)+q_{kp}\le E'+E''.$$

Indeed, the output value is at least $w(X)+B_{U-k}$ and [the detour inequality](TriangleFree/BranchOutside.lean) uses $L_{ik}+L_{jk}+q_{kp}\le\lambda_k+L_{ij}$.

First consider a failed page bound with a leaf terminal $j$. Maximize the excess among these failures with the other terminal $i$ fixed. The pair $j,k$ is safe, so $E''\le0$. Hence $E'>E(X;i,j)$ and $E'>q_{kp}$. The first output must complete a page on $kp$ with $i=p$, whose gain is at most $q_{kp}$. This gives a [strictly larger failure](TriangleFree/BranchMaximum.lean) in the same finite set.

Finally each split output has a leaf terminal, so its bound is available. If both require a charge, then $i=j=p$. They cannot complete the same page, since they would both use the same spoke at $k$, contradicting preservation of the combined incidence there. The [shared bound](TriangleFree/BranchCharge.lean) gives $E'+E''\le q_{kp}$. Eligibility suffices if only one charge is needed. This contradicts positive excess and completes the induction.

**Remaining comparison.** The price used here is the original deletion price. Moving a positive central rebate to one endpoint changes the required inequalities. In particular a path containing that endpoint and avoiding the other may require an extra deduction. Release 70 above proves the adjusted two-page bound and the central path deduction. Release 71 proves the full replacement. Formalization of the final comparison is in progress.

## Release 68 · Simultaneous switching

Let $X,Y$ be simple 2-matchings in a finite simple graph, and $T$ any set of triangles avoided by both. Other triangles may be present. Write $d_X$ for the degree vector of $X$. For each edge $e$ let $b_e$ be the vector with a one at each endpoint and zeros elsewhere.

**Theorem.** [A single partition](TriangleFree/ShiftConformal.lean) $\mathcal C$ of $X\triangle Y$ into nonempty parts has the following properties. For $U\in\mathcal C$, put

$$z_U=\sum_{e\in U}(\mathbf 1_X(e)-\mathbf 1_Y(e))b_e.$$

Each $z_U$ is integral, has even coordinate sum and satisfies $\|z_U\|_1\le 2$. At each vertex its coordinate lies between zero and the coordinate of $d_X-d_Y$. For **every** subfamily $\mathcal D\subseteq\mathcal C$, interchange the colors of the edges in its union. Both outputs avoid $T$, both degree vectors lie between the input vectors coordinatewise, and every edge retains its combined multiplicity. In particular every signed objective has the same total value. The assertion includes the empty difference. Connectivity of individual parts is unnecessary for this application.

### Proof of the partition theorem

1. **Separate the union into regions.** Use triangles of $X\cup Y$, including triangles outside $T$, joining two triangles when they share an edge. Each [region](TriangleFree/ShiftRegions.lean) consists of all the edges of one component, or one edge outside every triangle. A prescribed triangle present in the union lies wholly in one region. A triangle missing a union edge cannot be created.

2. **Keep a dense region together.** Write $s$ for its vertex count and $a$ for its edge count. If the two color degrees are $r_v,b_v$ and the simple union degree is $u_v$, then $|r_v-b_v|+u_v\le 2\max(r_v,b_v)\le4$. Hence the [total absolute change](TriangleFree/ShiftDense.lean) is at most $4s-2a$, which is at most two for $a\ge 2s-1$. Exchanging the whole region preserves both exclusions.

3. **Choose turns in a sparse region.** A turn pairs opposite exclusive colors at a vertex. The pairs there must form a partial matching. We require each prescribed triangle to contain a turn, so switching any collection of whole pairs leaves two opposite exclusive edges in the triangle. A common edge forces a turn at the opposite vertex. At its ends there is room for at most one more incidence of each color. [These choices are compatible](TriangleFree/TurnCommon.lean) and cover the required triangles meeting common edges or their endpoints.

   For the remaining exclusive triangles take an inclusion-minimal failed family. Any available turn must conflict with another requirement, since otherwise it can be added after deleting its triangle. [Deletion and repair](TriangleFree/TurnTip.lean) exclude a vertex of degree two. In the case of two same-color spokes there, the two possible hub turns have to be blocked by distinct triangles after redundant turns have been removed. The degree bound then saturates the hubs and permits the explicit repair. The active support grows from any one triangle by adjoining vertices with at least two neighbors already present. A failure to grow would split the turn requirements into [independent families](TriangleFree/TurnMinimal.lean).

   [The density argument](TriangleFree/TurnDensity.lean) applies to the actual active vertices. The ambient region can be grown from that set with at least two edges per added vertex, so the active support has at most $2s'-2$ edges on $s'$ vertices. All degrees are at most four, hence some active vertex has degree three. Its minority edge belongs to both incident triangles using that color pair. [The conflict argument](TriangleFree/TurnCore.lean) gives a hub with $t\in\{3,4\}$ neighbors spanning at least $t$ edges and containing a required triangle together with the hub. This already attains the sparse bound on $t+1$ vertices. Growing further would spend two edges at every step and at least three at the final vertex. Thus the active support has at most five vertices.

   On [four vertices](TriangleFree/TurnFour.lean) each triangle offers at least two centers and each center can be offered by at most two triangles. Hall's theorem assigns distinct centers. On five vertices, the four rim vertices have degree exactly three by the density bound. [The rim argument](TriangleFree/TurnFive.lean) forces a color contradiction. This proves [sparse_cover](TriangleFree/TurnSparse.lean).

4. **Group the linked edges.** Begin with single edges and join parts crossed by a prescribed turn. The two joined incidences cancel, so the number of unpaired ends remains at most two. [Internal cancellation](TriangleFree/ShiftTurnsCancel.lean) bounds the absolute shift even if a vertex is visited repeatedly. [Assembly](TriangleFree/ShiftUniversal.lean) gives a partition safe for simultaneous switches. Finally, whenever two parts have opposite signs at a coordinate, their union saves at least two units of absolute change by integrality. [Minimizing the part count](TriangleFree/ShiftFuse.lean) therefore yields conformal shifts. Discard unchanged edges and empty parts. Every subfamily now has the claimed degree bounds.

## Reservation exchange and accumulated capacity

A reservation $r$ with nonnegative integral coordinates permits a solution $(X,b)$ when $X$ avoids $T$ and $d_X(v)+\operatorname{load}_b(v)+r(v)\le2$ everywhere. Its score is $w(X)+F(b)$. An occupancy bit takes one unit at its location. Locations may repeat.

**Theorem.** Suppose the finite table contains the all-zero word of score zero and satisfies valuated two-bit exchange. Take two feasible solutions with reservations $r,s$ and choose $i$ with $r_i>s_i$. [The outputs](TriangleFree/OccupyExchange.lean) have reservations $r+z,s-z$ for a conformal shift towards $s-r$ of the form

$$z=-e_i-e_j,\qquad z=-e_i+e_j,\qquad\text{or}\qquad z=-e_i.$$

The last option is excluded for two pairable inputs. The first can take $j=i$ only when there are two units of difference. Total score does not decrease. No ordinary edge absent in both inputs appears, and each incident ordinary edge keeps its combined multiplicity at every vertex deleted in either input. [The initial case](TriangleFree/ShiftCritical.lean) has no assumption on occupancy or exchange. The more general [encoding](TriangleFree/OccupyBase.lean) allows several realizations of one load, with a matching upper envelope of scores in both directions.

**Proof.** Use the preceding edge parts, a column for each differing occupancy bit, and signed columns for the two unused-capacity vectors. The columns sum to $s-r$. Write $z$ for a group sum and $q$ for its number of differing occupancy bits. [Conformal merging](TriangleFree/OccupyRound.lean) in one extra nonnegative coordinate gives $\|z\|_1+q\le2$. Pairable inputs give even $\sum_v z_v+q$, since the ordinary degrees have even total, the [table has even parity](TriangleFree/OccupyTable.lean) and unused units can be paired.

Select a group decreasing coordinate $i$. With no occupancy bit, switch just that group. Otherwise it carries exactly one bit. Each group with two bits has zero residual shift. Price its switch by the change in ordinary score, project the two bits to their fixed parity and optimize over both possibilities. [Valuated exchange after projection](TriangleFree/OccupyParity.lean) pairs the selected singleton with a second singleton. Undo the projections separately for the two outputs. The two choices can differ on two-bit groups. [The cost calculation](TriangleFree/OccupySelect.lean) includes that freedom. At a deleted vertex every column has the same weak sign, so a group with zero shift there cannot contain a nonzero column there. [Reconstruction](TriangleFree/OccupyDecode.lean) consequently preserves each affected ordinary multiplicity. The independent slack bounds prove feasibility on both sides.

[Wired gate systems](TriangleFree/OccupyNetwork.lean) admit this encoding with complemented boundary bits and an empty realization of score zero. Concatenating two tables of possibly different arities [adds their loads and scores](TriangleFree/OccupyStack.lean). The shared capacities are imposed on the sum. [The induction](TriangleFree/OccupyStage.lean) carries exchange through any sequence of such additions. Given a valid deleting replacement of this kind whenever two prohibitions overlap, it reaches edge-disjoint prohibitions in at most $|T|$ steps and retains the original optimal witnesses and the gain bounds. Constructing the local replacement is an open hypothesis.

## A refinement by degree profile

For an indecomposable pair of original feasible words, switching one proper part would give a nontrivial split. Hence [the entire degree difference](TriangleFree/ScenarioDegree.lean) has absolute sum at most two and even total. Index the possible differences $d_M-d_N$ by two optional signed units, allowing repetitions. The $(2n+1)^2$ indices can repeat the same vector. For an equal degree vector keep the second matching at $M$. Otherwise use $N$ in both copies. With canonical nested slack bits, [the doubled pair is indecomposable](TriangleFree/ScenarioDouble.lean). Indeed, a split must assign the original two words in the first copy. In the unequal case equality of the two copy degrees forces the same assignment in the second copy. In the equal case that copy is fixed throughout. Nested slack then determines the remaining bits.

Each block imposes [the original screen and the fixed profile](TriangleFree/ScenarioScreen.lean) on every record. A [homogeneous sum of matrices](TriangleFree/ScenarioSum.lean) gives a single lift. If $b=(2n+1)^2$ and the original lift has $d$ auxiliary variables and $r$ rows, the refined lift has $b(m+d)$ auxiliary variables and $br+2m$ rows. For every $k\ge1$,

$$D_M\subseteq C^{\mathrm{profile}}_k(M)\subseteq C_k(M).$$

[The first inclusion](TriangleFree/ScenarioExtension.lean) uses the single block of the canonical lift and splitting in the original family. [The second](TriangleFree/ScenarioMatrix.lean) follows by forgetting the profile on each summand and adding the projected vectors. No strictness is asserted. For $k\ge3$ each normalized block gain $y$ satisfies $\langle b_v,y\rangle=-p_v$ for every incidence row $b_v$ and the block's prescribed shift $p$.

[Exactness is equivalent](TriangleFree/ScenarioOutcome.lean) to nonpositive gain on all sound normalized laws in individual blocks for all critical supporting objectives with their priced forests. A positive sum would have a positive summand. In particular a candidate comparison may use the full degree vector without asking further questions. It still has to control the compatible edge choices and their joint credits.

## Original L66 results

Write $n=|V|$, $m=|E|$, let $M$ be any feasible incumbent, and denote the projected cone of `G.system k M` with tight elementary rows by $C_k(M)$. The target cone $D_M$ is generated by all $N-M$ for feasible $N$.

| Lean result | Proven scope |
| --- | --- |
| [system_forward, decrease_budget](TriangleFree/StarSystem.lean) | $D_M\subseteq C_k(M)\subseteq C_j(M)$ for $1\le j\le k$ |
| [system_ordinary, system_free](TriangleFree/StarSystem.lean) | For $k\ge3$, every signed objective maximized at $M$ even when triangles are allowed is nonpositive on $C_k(M)$. This gives equality for triangle-free host graphs. |
| [system_width, system_cover](TriangleFree/StarSystem.lean) | Equality for graphs admitting the stated bag layout of size at most $k$, or a vertex cover of size strictly below $k$ |
| [system_complete, system_matching, system_factor](TriangleFree/StarOutcome.lean) | Equality on all graphs for positive $k\ge n$. In the indicated regimes the optimization theorems require only correct LP replies. |
| [exact_iff_no_violation](TriangleFree/StarObstruction.lean) | For $k\ge3$, equality is equivalent to the absence of a positive normalized law for a critical objective. |
| [critical_witness](TriangleFree/StarOutcome.lean) | Every failure has one nonnegative supporting objective with rich ties, a strict gap when triangles are allowed and a nonempty family of indispensable forbidden triangles. |

### Construction and extension

The [doubled graph](TriangleFree/DoubleGraph.lean) has two copies of each edge and two distinguishable slack edges between corresponding vertices. Each copy avoids triangles and slack brings both degrees to two. Duplicating a matching and filling unused degrees proves surjectivity. For an indecomposable projected change, a [closest lift](TriangleFree/DoubleClosest.lean) in its fiber is indecomposable upstairs. A split upstairs would project to a trivial split, leaving one part in the target fiber with smaller Hamming distance unless the split was trivial already. The extension proof also works directly by splitting in the doubled family.

One query reads both copies of a vertex, both slack bits and eight ternary labels. A record is a set of question-answer pairs. Inconsistent records have zero mass. A nonzero law is normalized at the empty record and obeys the marginal equations for every further question, including repetitions. The [matrix](TriangleFree/QueryRows.lean) uses a homogeneous mass variable for each record of size at most $k$. The [projection proof](TriangleFree/QueryPoint.lean) handles zero total mass as well. If $d$ is the auxiliary dimension, [the size bounds](TriangleFree/StarLift.lean) are

$$
d\le \bigl(1+4\cdot3^8 n(m+1)^4\bigr)^k,\qquad
r=(2+2n)d+2m.
$$

Here $r$ counts lift rows before appending tight elementary inequalities. The size estimate concerns the matrix. The definitions use finite choice and do not yet supply an executable polynomial-time constructor.

The [tests](TriangleFree/StarSystem.lean) require agreement of the two ends of an edge, forbid selected triangles, enforce the doubled degrees, balance signed changes and reject detectable local splittings. They bound the length of chains of edge-sharing triangles and the number of triangles through each edge. Fully queried components must pass the odd-degree and net sign checks. New edges known to be singleton components must have opposite labels when they meet. An [internal recoloring](TriangleFree/InnerRigid.lean) changes only edges with both endpoints queried. Every triangle through a changed edge is then visible to the test. The tests use no objective information.

### Why there are at most two odd vertices

A visible triangle has all its edges in the union of the incumbent and the other matching. Group visible triangles by shared edges. A component uses precisely the edges of its triangles. The degree $d_x$ in its simple graph counts a common edge once, while $a_x$ counts it twice. Put $o_x=a_x\bmod 2$. The [two-odd-vertex theorem](TriangleFree/EarTwo.lean) holds for each pair of feasible words admitting only trivial degree-preserving splits. [Rigidity](TriangleFree/DoubleRigid.lean) follows from indecomposability upstairs.

Suppose at least four vertices are odd. Write $s$ for the component order and $e$ for its simple edge count. Starting with any triangle, one can add vertices along shared edges, gaining at least two edges per vertex. Thus $e\ge2s-3$. Each charge $4-d_x-o_x$ is nonnegative and covers the common edges incident to $x$. Its total is $4s-2e-\sum_x o_x\le2$.

* At $e=2s-3$, the last vertex outside any chosen starting triangle has degree two. Such a vertex costs at least one unit. If it costs only one, it has a common edge and the other endpoint also costs at least one. Hence some triangle already costs at least two. Restarting there gives another positive charge outside it, a contradiction. Four odd vertices guarantee that an outside vertex exists. See [the seed argument](TriangleFree/VisibleEarCost.lean).
* Consequently $e=2s-2$, [every charge vanishes](TriangleFree/VisibleEarDense.lean), there are no common edges and the minimum degree is three. Each triangle after the first adds at most two new edges. Hence the number $q$ of triangles is at least $s-1$. Since $3q>2e-s$, [double counting](TriangleFree/EarDouble.lean) gives a vertex incident with at least as many triangles as neighbors. Each edge belongs to at most two triangles by [the twin argument](TriangleFree/VisibleSpine.lean). Thus the neighbors induce a 2-regular graph on three or four vertices. The hub and its neighbors already have $2s'-2$ edges on $s'$ vertices. Growing further would leave a final vertex of degree at most two. [This closes the wheel](TriangleFree/EarGeometry.lean).
* Only $K_4$ and the wheel with four rim vertices remain. For each permissible coloring, [a rim reflection](TriangleFree/EarWheel.lean) preserves both colored degrees at every vertex and changes a color. The finite checks on six and eight bits use [kernel reduction](TriangleFree/EarWheelTest.lean). The [transfer proof](TriangleFree/EarTransferPerm.lean) keeps every exterior edge fixed and rules out new monochromatic triangles. A degree-three rim vertex excludes total reversal. This contradicts rigidity.

The [component size bound](TriangleFree/VisibleComponent.lean) is 57. It uses the exclusion of a [chain of 20 triangles](TriangleFree/VisibleChain.lean) with nonconsecutive triangles sharing at most one vertex. This bound suffices for bounded exploration. It does not imply the sharper seven-vertex classification or exterior test used in the manuscript.

### Simultaneous signs and local observation

The [first-copy partition](TriangleFree/NetFirst.lean) puts each visible component into one block. Remaining edges, including all second-copy edges and slack edges, receive singleton blocks. Unchanged singletons contribute zero. [Counting the two colors](TriangleFree/NetDegrees.lean) identifies the degree of each block at each site. Thus every block has at most two odd sites. [A single labeling](TriangleFree/NetFull.lean) now works before any later prescription of internal turns. For disjoint within-block turns of opposite colors, [reorientation](TriangleFree/SignReplay.lean) preserves the nets and completes the turns. [Slot accounting](TriangleFree/SignTotals.lean) preserves signs and load differences across the resulting groups.

On a fully read component, [closure](TriangleFree/EarClosed.lean) identifies the actual component of an encoded pair. A first missing triangle would share an edge with a known one, so its three edges are all witnessed at known vertices. On a positive local record with $|S|+57<k$, [exploration](TriangleFree/NetExplore.lean) needs at most 57 more questions starting from a reported triangle. Each answer increases the number of queried vertices within the growing component, even if it enlarges the component. One spare query guarantees [feasibility of the reported matching](TriangleFree/StarSparse.lean). At every completed record [the net signs](TriangleFree/NetOutcome.lean) are all zero or are $+1,-1$ at the two odd vertices and zero elsewhere. [Singleton pairing](TriangleFree/NetSquare.lean) applies once the two new edges are certified singletons. Release 70 proves the geometric assertion outside Lean and gives a conditional Lean theorem for the transcript.

### Reverse inclusion and the residual objective

For an objective unchanged by allowing triangles, use one gate at each doubled vertex. Each gate accepts the allowed words with exactly two occupied positions. [Exchange](TriangleFree/StarExchange.lean) follows by swapping opposing differences. [Wires](TriangleFree/StarWires.lean) equate incidences, and [ownership](TriangleFree/StarObjective.lean) charges each original edge once. The signed observations have opposite values at the ends of each wire and sum to zero at each gate. [The ordinary comparison](TriangleFree/StarCompare.lean) applies L65. The sum of the gate credits equals $w\cdot y$ on a normalized direction $y$, so it is nonpositive. This comparison uses $k\ge3$ independently of the size and degree of the graph.

A second argument [glues the bag marginals](TriangleFree/DoubleGlue.lean). Starting from the empty bag, attach a fresh vertex to a subset of a previous bag, using at most $k$ vertices in the new bag. If the bags cover both ends of each edge, the realized answers give a mixture of feasible matchings. For a particular supporting objective, one may [drop zero-weight edges](TriangleFree/DoubleSupport.lean) before checking bag coverage. A [vertex cover](TriangleFree/DoubleCover.lean) of size below $k$ gives a separate proof. Taking all but one vertex yields the general bound, with $k=1$ sufficient for the empty graph.

For $k\ge3$, [the reduction](TriangleFree/StarCritical.lean) allows a potential separating objective $w$ to be chosen nonnegative, with each edge used in some optimum and each vertex slack in some optimum. For every nonzero supporting objective already covered by any of these comparisons, some $w$-optimum is strictly suboptimal for that objective. In particular [every triangle is slack](TriangleFree/StarSlack.lean) in some $w$-optimum. The witnesses can differ. The support of $w$ escapes both small covers and small layouts.

An inclusion-minimal family $T$ of forbidden triangles preserving the optimum can be fixed before the direction. Each $K\in T$ has a positive gain $D_K$ when its prohibition is removed, with $D_K\le w_e$ for every $e\in K$. [The replacement induction](TriangleFree/PageInduction.lean) preserves the optimum, ties on retained edges and lower bounds on surviving gains, and takes at most $|T|$ steps **given a valid step at each overlap**. By [reservation exchange](TriangleFree/OccupyExchange.lean), [two pages sharing an edge](TriangleFree/PageShared.lean) satisfy $D_K+D_L\le q_e$ and [the forest has a root description](TriangleFree/ForestRoot.lean). It suffices for each new occupancy system to have valuated gates and a zero-load realization of score zero, with the terminal polarity and locations specified. A [two-vertex counterexample](TriangleFree/ForestBarrier.lean) rules out deducing it from readiness alone for arbitrary finite occupancy.

The [six-port triangle gate](TriangleFree/ProbeTriangleGate.lean) satisfies exchange and [preserves signed price](TriangleFree/ProbeTriangleEncode.lean). [Adaptive observations](TriangleFree/ProbeObservations.lean) require $3d\le k$ for probes of depth $d$, together with agreement, opposite signals and conditional balance. [Laminar grouping](TriangleFree/ProbePartition.lean) handles arbitrary directed terminal trails. These pieces still require simultaneous graph wiring, concrete value-preserving replacements and the credit inequality for all indispensable families, including overlaps. A uniform budget for that comparison would complete the geometric step.

## L65 and the gate theorem

**L65 is complete.** For every feasible finite system of gates with rational scores satisfying valuated exchange, [the laminar dual theorem](TriangleFree/LaminarDual.lean) gives an optimal assignment and a valid family of parity rows. The [rational certificate](TriangleFree/RationalCertificate.lean) uses at most $nm$ rows for $n$ gates of arity $m$. The same certificate works for **all** optimal assignments.

## The exact statement

The ports are paired by an involution, with fixed points allowed for padding. An assignment chooses an accepted binary word at every gate and agrees on both ends of each wire. Scores may be signed. The exchange inequality is given below. There are no restrictions on revisits, the number of active centers, ties or the sizes of the individual gate domains.

A test reads the parity of a subset of one gate's ports, with an optional complement. In a valid row the tests have disjoint port sets, cover both ends of each used wire, omit the fixed points and have odd total bias. Consequently every feasible assignment satisfies at least one test in each row. Across rows, the supports of tests at each gate form a laminar family. See [the definitions](TriangleFree/DualRows.lean).

Let $b_{rv}(X)$ count the tests of row $r$ at gate $v$ that read one on $X$. Lean proves the existence of rational prices $\pi$ opposite on paired ports, strictly positive fees $\lambda_r$ on the retained rows, and rational caps $c_v$ such that every accepted word $X$ at gate $v$ satisfies

$$
F_v(X)+\pi_v\cdot X+\sum_{r\in R}\lambda_r b_{rv}(X)\le c_v.
$$

There is a feasible assignment attaining $\sum_v c_v-\sum_{r\in R}\lambda_r$. A feasible assignment is optimal exactly when it attains all its gate caps and satisfies exactly one test per retained row. The same upper bound applies to local probability distributions with matching one-bit marginals on wires and expected test count at least one per row. See [weak duality](TriangleFree/DualBounds.lean).

| Lean theorem | Conclusion |
| --- | --- |
| [Search.laminar_dual](TriangleFree/LaminarDual.lean) | Exact bound on every admissible rational local distribution |
| [Search.bounded_dual](TriangleFree/BoundedDual.lean) | At most $nm$ rows, each tight at the recovered assignment |
| [Dual.rational_certificate](TriangleFree/RationalCertificate.lean) | A single rational certificate characterizes all feasible optima |
| [Search.Position.bounded_search](TriangleFree/LaminarDual.lean) | Termination and a uniform bound on the number of price segments |
| [exact_of_credits](TriangleFree/CreditBound.lean) | Graph cone equality given extension and comparison data |

## Reproducing the proofs

Use the pinned Lean 4.35.0 toolchain. With Elan, Git and Python 3.9 or later installed, run the following commands at the package root.

```sh
lake exe cache get $(awk '/^public import Mathlib[.]/ {print $3}' TriangleFree/*.lean Solution.lean | sort -u)
python3 -B -S verify.py
```

The cache is optional. The second command builds the package and checks [58 executable checks and 71 proof examples](verification/fixtures/Tests.lean.in). [Audit](verification/fixtures/Audit.lean.in) traverses the proof dependencies of the theorem declarations of every project module. [The verifier](verify.py) checks coverage against the files and the named theorems, including private lemmas. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The two Python checks for the square run separately after the Lean audit. For incremental work use `lake build TriangleFree.QueryTime`. See [dependencies](DEPENDENCIES.md) for provenance.

## Exchange and parity

Let $S$ be a set of binary words of length $m$ and $F$ a table on $S$ over a linearly ordered field. Write $X^{ij}$ for $X$ with the two distinct bits $i,j$ changed. Given $X,Y\in S$ and $i$ where they differ, exchange requires a second differing bit $j$ such that both changed words belong to $S$ and

$$
F(X^{ij})+F(Y^{ij})\ge F(X)+F(Y).
$$

**Theorem.** Exchange holds if and only if, whenever adding prices to the individual bits leaves exactly two maximizers, they differ in two bits. No parity assumption is needed.

For the forward implication exchange the two maximizers. Both changed words must again maximize. Conversely, fix a position $i$ and take a failing pair of minimum distance $d$ for this position. Distance two cannot fail. Restrict attention to the face where the common bits of the pair are fixed. For every other differing bit $j$, choose

$$
F(Y^{ij})-F(Y)<a_j<F(X)-F(X^{ij}),
$$

omitting a bound when its changed word is absent. Failure makes these strict inequalities consistent. Choose signed rewards for changes from $X$ equal to $-t$ at $i$ and $a_j+t$ at $j$, where

$$
t=\frac{F(X)-F(Y)-\sum_j a_j}{d-2}.
$$

Then the endpoints tie. Every available exchange of the specified form from either endpoint loses strictly. If a third word maximized on the face, it would differ at $i$ from one endpoint at distance less than $d$. Exchange with that endpoint would improve the third word. Thus precisely the two endpoints maximize. A sufficiently large penalty keeps all other words outside the face from maximizing. This contradicts the hypothesis, also when $d=1$.

See [Exposure](TriangleFree/Exposure.lean), [Exchange](TriangleFree/Exchange.lean) and [Complement](TriangleFree/Complement.lean), in particular `exchange_iff_twoMax`. Exchange implies that all mutual distances are even. [Parity](TriangleFree/Parity.lean) proves that projecting two bits onto their parity and maximizing over the fiber preserves exchange. [ParitySites](TriangleFree/ParitySites.lean) deals with repeated projections and complementary reference bits.

In [ParitySystem](TriangleFree/ParitySystem.lean) take a product of gate tables. At each internal wire project its two bits to their parity and fix this parity to zero. This enforces equality. The remaining free terminals have a valuation and its score is the attained maximum over all compatible assignments. The two assertions are `ParitySystem.valuation` and `ParitySystem.score_iff`. Gates have a common padded arity. Fixed points of the involution represent free positions, including padding.

## Why a collision is necessary

A turn at the current maximizing word changes two bits and yields another maximizer. A wire is in disagreement if its two current bits differ. Choose one such wire as root. Its two ends are inputs. From an input follow any turn. If the other end of the turn belongs to a different disagreement, we have a hit. If its wire agrees, the mate of this end becomes an input. A collision is a turn joining two inputs.

**Lemma.** In the absence of a collision, a hit removes exactly the root disagreement and the disagreement hit. All current words can be changed simultaneously to maximizing words.

Take a shortest walk to the hit with turns $(a_i,b_i)$ in order, entering each turn at $a_i$. An edge from $a_i$ to a later input is a collision. An edge from $a_i$ to a later output gives a shortcut. Repeated occurrences are excluded by the same arguments. Restrict the ordered list to one gate. Suppose that the suffix after $(a,b)$ has been flipped simultaneously, giving a maximizing word $Y$. Apply exchange at $b$ between $X^{ab}$ and $Y$, where $X$ is the original word. Any partner $j$ in the suffix would make $X^{aj}$ maximizing, contrary to the two exclusions. Thus the partner is $a$, and $Y^{ab}$ maximizes. Induction proves the claim at each gate. Intermediate wires change at both ends and the first and last wires change at one end each.

This is [Walk.ordered](TriangleFree/Reach.lean), [OrderedTurns.tight](TriangleFree/Augment.lean) and [hit_augment](TriangleFree/HitResult.lean). The argument uses neither genericity nor a bound on the number of cycles.

**Lemma.** Suppose the ordinary edge system is feasible. Fix its rational scores and any additive real perturbation. Among all assignments maximizing separately at each gate under some opposite wire adjustments, choose one minimizing the number of disagreements. For each of its remaining disagreements there are adjustments preserving these very words as maximizers and producing a collision from that root.

Suppose otherwise. Fix the root and maximize the number of reached inputs over the adjustments keeping the chosen words tight. Both extrema exist because only finitely many sets of ports occur. A hit would contradict minimality. [Advance](TriangleFree/Advance.lean) proves that in the absence of a hit or collision the first simultaneous price event keeps all inputs and yields a collision, a hit or a new input. The first is excluded by assumption, the second by the preceding lemma and the last by maximality. This proves [MinimalFaults.collision](TriangleFree/Collision.lean). The price adjustments may depend on the root. The extremal choice is an existence argument.

## What follows from the first collision

We count the two ports of a disagreeing wire separately. Let $F$ be a rational valuation at each gate. Fix an additive perturbation $d$ whose entries are independent over the rationals together with $1$. Write $G=F+d$ for the resulting gate scores, where the perturbation of a word is the sum over its set bits.

**Theorem.** Suppose a feasible assignment exists. There is a terminal history for $G$, or one can choose opposite adjustments $\pi$, a collection of local maximizers at $G+\pi$ with the minimum number of disagreements over all such choices, and a cycle with precisely one disagreement. Its parity row $r$ can be given a positive charge $\lambda$ and the remaining ordinary prices can be changed by opposite adjustments $\sigma$. The projected reference stays tight. One of the following holds.

1. At the original gates there are local maximizers of $G+\pi+\sigma+\lambda r$ reading exactly one test of $r$ as one. All their disagreements belong to the old targets outside the cycle. This saves at least one wire. A hit without a crossing saves at least two. If the words now agree we have a terminal history.
2. There is a second cycle with precisely one disagreement on the system with the center. It gives a distinct row $s$ on the original variables. Both rows are valid and form a laminar family. At the current prices there is a maximizing lift reading every test of $s$ as zero. For any further charge $b$, projecting twice and charging the surviving coordinates gives the exact maximum of $G+\pi+\sigma+\lambda r+b s$ over each fiber at each real gate. The projected scores satisfy exchange.

Here a row in a score denotes the local sum of its tests. The assertion about $b$ concerns scores. It does not assert that a specified reference stays tight for arbitrary $b$. See [first_stage](TriangleFree/Continuation.lean), [after_first](TriangleFree/Fork.lean), [repair_paid](TriangleFree/Repaired.lean), [violated](TriangleFree/TwoRows.lean) and [reprice](TriangleFree/TwoPrices.lean). Two applications in [Tests](verification/fixtures/Tests.lean.in) cover the case of no exterior target and a hit when at most one target wire remains.

### Removing a common stem

By the preceding lemma we may choose any remaining disagreement and obtain a collision. Join the two walks using the turn between their inputs, reversing one walk. Choose a shortest return at these prices, allowing changes of the maximizing words and of the root that preserve the other disagreements. Suppose it returns to the same end $p$ of the root. Switch its first turn $(p,q)$. If $q$ is free the root disappears, contradicting minimality. Otherwise the disagreement moves to the wire of $q$.

An interior turn that could use a shortcut from $p$ would give a shorter return by taking a prefix or the reverse of a suffix. When the shortcuts are absent, exchange preserves the interior turn under the switch. The last turn to $p$ can now end at $q$. If the walk reaches the new root earlier, truncate it there. Either way the new return is shorter. See [Pivot](TriangleFree/Pivot.lean) and [Peel](TriangleFree/Peel.lean).

A return between opposite ends has a support closed under taking wire mates. Write $p,c,w$ for the numbers of ports, turn components and wires in this support. Each component has at least two ports, the density bound gives $c\ge w$, and a wire has at most two ports. Thus

$$
p\ge 2c\ge 2w\ge p.
$$

All inequalities are equalities. There is a unique partner in each component and no free port. Alternating these partners with wire mates gives a cycle through the root. A gate may still occur several times. See [SecondCycle](TriangleFree/SecondCycle.lean) and [Extract](TriangleFree/Extract.lean).

### Why the first charge can increase

At each real visit replace the pair by the parity of its changes from the reference. Call the resulting bit a mark. All reference marks are zero. [FirstRow](TriangleFree/FirstRow.lean) constructs the row and its history, and [FirstProjection](TriangleFree/FirstProjection.lean) computes the fiber maxima.

Delete the cycle wires. The branches of two different visits cannot meet, by the density bound applied to the cycle together with a connecting path. Projection at zero charge cannot merge two turn components. Suppose a projected maximizing assignment activates a mark without adding exterior disagreements. Keep its branch and reset every other branch to the reference. Splicing whole components preserves maximality. There is now just one active mark. Orient the pairs around the cycle starting there. The zero marks allow the required reversals, so expansion removes the root. This contradicts minimality. See [Branches](TriangleFree/Branches.lean), [FirstLift](TriangleFree/FirstLift.lean) and [ZeroFee](TriangleFree/ZeroFee.lean).

Consequently none of the searches from the fresh marks can hit a target at zero charge. [NoReturn](TriangleFree/NoReturn.lean) excludes a return to a mark at this point. Add the search directions. The original feasible assignment projects to a witness that pays at least one mark. [Charge](TriangleFree/Charge.lean) gives a positive first segment on which the upper bound decreases by exactly the length of the step. At a positive charge take the union of the reached inputs. In the absence of a hit or crossing, another price step preserves these inputs and either gives an event or adds an input. Maximize the size of the reached set to obtain an event. See [ManyAdvance](TriangleFree/ManyAdvance.lean) and [Progress](TriangleFree/Progress.lean).

### Expansion or a second row

At a positive charge both orientations remain tight at each unmarked pair of a maximizing lift. To see this, compare the lift to a zero reference with the opposite first bit at this pair. Apply exchange before adding the charge. A partner outside the pair would earn twice the positive charge on this test across the two words. No other test can lose in total because the reference reads zero there. This contradicts maximality. Thus the partner is the other bit of the pair. Repeating the argument permits all reversals required for [expansion](TriangleFree/FirstPaid.lean). A [hit without crossing](TriangleFree/ManyHit.lean) selects one mark and removes another disagreement.

A crossing gives a walk between marks. Different marks close the walk through the center. A return to the same mark requires another shortest-return argument. [Stem](TriangleFree/Stem.lean) tracks the selected mark as the root moves. Encountering a free position gives an expansion. Otherwise there is a return between opposite ends of an exterior wire.

For either closed return, [FirstVariation](TriangleFree/FirstVariation.lean) computes the value of every integral combination of tight turns. Opposite prices cancel on balanced exterior changes. The center contributes the equation that the sum of mark changes is zero, so its fee cancels as well. [ActiveGeneric](TriangleFree/ActiveGeneric.lean) and [Center](TriangleFree/Center.lean) recover the genericity needed for the same density argument at the new maximizing words.

If the cycle uses the center, its turn consumes the selected mark and one other mark. Every remaining mark survives, since a real site using such a mark would force its mate to occur at a second center visit. [NextRow](TriangleFree/NextRow.lean) proves this and [Installation](TriangleFree/Installation.lean) carries out the simultaneous edits. At least one real site is present. Its new test is absent from the previous frontier, so the two rows are distinct. [NextZero](TriangleFree/NextZero.lean) proves that each test vanishes on the lifted reference. [NextRead](TriangleFree/NextRead.lean) identifies a fixed projected coordinate for each test on **every** original word. Composing the two fiber maxima and pricing these coordinates proves the score assertion.

## Contraction with several centers

A [position](TriangleFree/Position.lean) keeps the original gate system fixed. Each live center has a nonempty set of marks, disjoint from the other sets. A mark has a real end and a copy at the center. The real gate tables are maxima over the original words with the frozen adjustments included. Prices still subject to change are kept separately. We require maximizing real words and one selected argument per center. Their bits need not yet agree.

**Theorem.** Consider a tight cycle with one disagreement, with pairwise disjoint visits and at most one visit to each center. Assume that every surviving old mark agrees with its center. We may contract the cycle, absorbing all the centers it visits. For any choice of the new selected argument, the following properties hold.

1. The projected gate tables satisfy exchange. Balanced integral variations of value zero have even changes at each port. In particular the density condition for the next search still holds.
2. The new row is distinct from every earlier row. The enlarged history is valid. Every old charge, each local maximum and the dual upper bound are unchanged. The new charge is zero. Only the selected new mark disagrees among the marks.
3. Exactly one live real port disappears per real visit. With $n$ gates of arity $m$ there can be at most $nm$ contractions without an expansion, even with intermediate changes of the active prices and maximizing words.

See [contract](TriangleFree/Transition.lean), [the count](TriangleFree/LiveCount.lean) and [the price identity](TriangleFree/UpperBound.lean). A [return to the opposite end of the selected wire](TriangleFree/AdvancePosition.lean) suffices under the stated positivity and agreement conditions. [Resume](TriangleFree/Resume.lean) applies the construction to both outcomes of the first paid search. The remaining state has either a paid center with an ordinary disagreement or two rows with the second already installed.

### Lifting an integral variation

Write $y$ for a balanced variation after contraction. Lift every generating word by taking a maximizer in its fiber. At an absorbed center $g$, let $s_g$ be the sum of changes on its surviving marks. Assign $-s_g$ and $0$ to its two visited arguments, even if it has no surviving marks. This gives zero total at each old center. The other center arguments copy their real changes. Off the cycle all wires now balance.

At a real visit let $M_i$ be the change of its new mark. At a center visit put $M_i=s_g$. The new center equation is $\sum_i M_i=0$. In reference coordinates the two changes $L_i,R_i$ satisfy $L_i-R_i\equiv M_i\pmod 2$. Thus $\sum_i(L_i-R_i)=2a$ for an integer $a$. Starting at $a$ and subtracting these differences in order ends at $-a$, as required by the closing disagreement. Add the same integer to both changes at each visit to obtain this sequence. These additions are multiples of certified tight turns. They cost zero and preserve every center equation. This proves [the lifting theorem](TriangleFree/BalancedLift.lean) for arbitrary values, including nonzero ones. When the value is zero the preceding invariant forces all corrected changes to be even. The exterior changes and all pair parities have survived, so $y$ is even as well.

[The updated labels](TriangleFree/UpdateFrame.lean) merge the two tests of each real visit. Each inherited mark retains its test. Freeze the adjustments on the hidden wires and the charges of the absorbed centers. [Maximization on a fiber](TriangleFree/Freeze.lean) commutes with the remaining prices because they are functions of the projected arguments. The real gate maxima stay unchanged and the same charges are subtracted once each. [Slack](TriangleFree/Slack.lean) expresses the difference between the bound and any feasible value as the sum of the gate losses and the charges times the excess numbers of selected tests.

### Preserving a zero witness

For each active mark we have a maximizing original word projecting to zero there. These words may differ from one mark to another. Both cases in [Resume](TriangleFree/Resume.lean) satisfy this assertion. [ZeroTransport](TriangleFree/ZeroTransport.lean) proves that a contraction preserves it. In fact the paid score of every original word is unchanged. For the new marks use a lift of the current reference.

Now vary prices linearly while the reference stays maximizing. At any fixed interior point, having a maximizing word with zero in a selected coordinate is equivalent to that coordinate belonging to a tight turn of total rate zero at the start. To see the forward implication, exchange the interior maximizer and the reference at the selected coordinate. The flipped reference maximizes at the interior point. Its score difference from the reference is affine and nonpositive at both ends. Hence it vanishes throughout the segment. Conversely a neutral tight turn stays tight, giving the required zero. In either case we can choose a **single original word** maximizing at both endpoints and projecting to zero there. The hypothesis on the reference is essential to this argument. [The simultaneous direction](TriangleFree/LiveDirection.lean) supplies the required turns.

### Which orientations can be recovered?

A maximizing lift after further contractions and changes of prices still attains the maximum in its own fiber at every previous step. Indeed the frozen score of a word is bounded by the maximum in the old fiber, which in turn is bounded by the maximum in the new fiber after adding the same adjustment. Equality at the ends forces equality throughout. See [Stack.pull](TriangleFree/Backtrace.lean).

Take two such lifts giving the same output at a single gate immediately after a contraction. Suppose exactly one of its new sites is selected. Subtract the two words at this gate, leaving the other gates fixed. In the preceding calculation $a$ must now be even, since the corrected change on the closing wire is even. Each unselected site contributes zero to the signed sum. Reversing the selected site would contribute $2$ or $-2$, contradicting divisibility by four. Thus the children of the selected site agree in the two lifts. See [divisible_four](TriangleFree/Rigidity.lean) and [Step.rigid](TriangleFree/Backtrace.lean).

**A limitation.** Agreement on all surviving wires and a maximizing zero witness at each site do not suffice to recover the hidden wires at arbitrary final prices. Here are two exchange tables, with their values in the indicated order.

| Gate | Words | Values |
| --- | --- | --- |
| $A$ | 000, 110, 011, 101 | $0,0,-1,-2$ |
| $B$ | 0100, 1000, 0111, 0010, 1101 | $0,0,-2,-1,-1$ |

Join the first two bits in reverse order. Leave the last bit of $A$ free and wire the last two bits of $B$ to fixed ones. Start with 000 and 0100. Each gate can flip its first two bits at no cost. The two wires have one disagreement. Mark a change in parity of the first two bits relative to the reference. Give each mark a unit bonus and pay ten on each of the last two bits of $B$, with opposite prices at the fixed ones. The peaks 011 and 0111 select just the first mark and agree with the exterior. Both gates also admit maximizing words with mark zero. The only fully compatible pair is 101 and 0111. The bound is $0+18-20-1=-3$ and the feasible value is $-4$. In particular the zero site at $B$ has no opposite orientation with this exterior. [Orientation](TriangleFree/Orientation.lean) checks exchange and these finite claims over the rationals.

This obstruction distinguishes price paths. If the two exterior prices sum to two and the fee is positive, all zero-mark words of $B$ score zero, whereas the two marked scores sum to twice the fee. Thus a continuous change of the price sum from zero to twenty cannot maintain both a strictly positive fee after the start and a maximizing zero witness throughout. [PricePath](TriangleFree/PricePath.lean) proves this over the reals. The example does not refute the prescribed search.

## Searching with an arbitrary family of centers

The following results hold for a feasible rational exchange system with an independent perturbation. Write $N=nm$ for the number of real ports, including free ones. A marked port has a second occurrence at its center. The real occurrence has the bit of the local maximizing word. The center chooses a singleton. An ordinary wire is faulty when its two bits differ. At the start of a phase, choose one faulty wire as root and freeze all other faults as targets.

### One simultaneous price direction

[Ready](TriangleFree/LiveBase.lean) permits only the root to disagree at a center. That disagreement has a selected copy and an unselected real mark. Only its center may have zero charge. Every marked output has a maximizing zero witness in the original gate. A quiet position has neither a collision nor a hit.

**Lemma (L64).** From a quiet position a single legal vector $d$ with entries in $\{-1,0,1\}$ advances the search to a positive first event $t$. At every $0\leq s\leq t$ the current words maximize, the charges are nonnegative, and the bound equals its starting value minus $s$. For each live mark there is one original word witnessing zero throughout this closed interval. The witness may depend on the mark.

The [direction](TriangleFree/LiveDirection.lean) gives each center a common rate determined by its selected argument and the completed rule for dormant centers. Ordinary rates are skew across wires, and the targets have rate zero. Every tight real turn has nonpositive gain, and each selected real mark has a neutral tight turn. Counting the two occurrences of every wire gives [slope minus one](TriangleFree/LiveSlope.lean) after subtracting the rates of active charges. [The value identity](TriangleFree/LiveValue.lean) holds in the original system, including the hidden charges.

The [first event](TriangleFree/LiveEvent.lean) is a vanishing fee or a new tight turn of positive gain, possibly both. If no fee decreases, continued descent would eventually violate the lower bound given by a feasible original assignment. The real turn of gain zero supplies the required zero at a selected mark. An unselected mark already has zero. A maximizing original word at both endpoints stays maximizing throughout the segment by affinity. See [LiveSegment.common](TriangleFree/LiveSegment.lean).

Let $u$ count unreached inputs on the doubled set of ports and let $b$ count decreasing dormant centers. The [rank](TriangleFree/LiveRank.lean) is $u(N+1)+b$. Existing reached inputs persist. If the set is unchanged and no fee expires, the recomputed decreasing set shrinks strictly. Thus [one search in a fixed layout](TriangleFree/LiveGuided.lean) takes at most $w=(2N+1)(N+1)$ price segments. No lower bound on $t$ is needed.

### From collisions to repairs

A [hit](TriangleFree/LiveHit.lean) without collision changes the maximizing words simultaneously. It removes the root and at most one target. A free port can resolve just the root. A [collision](TriangleFree/LiveCollision.lean) permits a contraction, preserving the target wires and bits. At insertion the new center [cannot collide immediately](TriangleFree/FreshReturn.lean). An immediate hit [undoes that very insertion](TriangleFree/LiveHitUndo.lean), even for an inherited mark. [PaidPath](TriangleFree/LiveHistory.lean) retains its predecessor.

**Lemma.** In a phase without releases a newly inserted center cannot expire. This holds for every vanishing fee in a tie.

For a new center $g$, keep a separate maximizing assignment with zeros on $g$, a singleton on every other active center and precisely the target disagreements with their original bits. The [alternate assignment](TriangleFree/LiveAlternate.lean) has slope $-d_g$ after subtracting the charges. The reference has slope $-1$. Maximality for a positive step forces $-d_g\leq-1$. Since $d_g\leq1$, equality holds at each gate. Thus this assignment stays maximizing and the fee increases by precisely the decrease of the bound. If a subsequent contraction leaves $g$ active, the alternate has to select exactly one new mark. [Parity](TriangleFree/FreshParity.lean) forces at least one. For the upper bound use [test weights](TriangleFree/LiveProbe.lean) on the doubled network. They charge no gain to a tight turn and bound the contribution of the deficient group from below by $-1$. This gives [uniqueness](TriangleFree/LiveUnique.lean), so [the assignment projects](TriangleFree/LiveCarry.lean). The [guard](TriangleFree/LiveGuard.lean) and [expiry theorem](TriangleFree/LiveExpiry.lean) now apply to a sequence of any length.

A [run](TriangleFree/LivePhase.lean) ends with repair or expiration. It uses $i\leq N$ contractions and at most $(i+1)w$ segments. The first phase with an empty family therefore repairs its root. If there are $j$ completed phases, the number of remaining ordinary faulty incidences is at most the initial number minus $2j$, by [Resolved.saves](TriangleFree/LiveDefects.lean) and [Episodes.bound](TriangleFree/LiveEpisodes.lean).

## Restoration and exactness

### Exact recovery with repeated visits

**Theorem.** Suppose a paid path from a bare system ends at a position $X$ where the two ends of every wire agree, including the copies at centers. There is a feasible assignment of the original system projecting to the prescribed assignment at $X$, with value exactly $X$'s bound. Its row family is $X.H$. The arity and the number of visits to a gate are unrestricted. See [PaidPath.exact](TriangleFree/DecodePaid.lean).

Each occurrence of a parity pair is named by two functions on the original words, one giving the first child and one the output. [Path extension](TriangleFree/PathAcross.lean) remembers the two orientations when all outputs on the path above the occurrence are zero. [Price motion](TriangleFree/LocalMotion.lean) at one gate moves to the first vanishing local fee and preserves the relevant maximizing words. [Removing all ties](TriangleFree/LocalBatch.lean) exposes children while preserving the projected maxima. Of the newly exposed outputs at most one is zero on the chosen word. [Local exposure](TriangleFree/LocalExpose.lean) gives both orientations at this output with earlier prescriptions fixed.

The local order need not be the order required by the global expansion. [Reversal at a specified cut](TriangleFree/DecodeFree.lean) first obtains the opposite orientation when the local order exposes the pair. It then restores the prescribed higher outputs and the other pairs of that layer. The singleton conditions needed for this argument follow from [the rows already recovered](TriangleFree/DecodeSingle.lean). Thus every reversal needed by [the global decoder](TriangleFree/DecodeStack.lean) is available. The earlier arity-three result is subsumed. [LocalCount](TriangleFree/LocalCount.lean) bounds the number of distinct recorded keys by $nm$. This count alone gives no algorithm for choosing all the lifts.

### Removing several zero fees

Use the [positive interior of the last segment](TriangleFree/BatchInterior.lean), including when the segment immediately follows insertion. A hidden row has a frozen positive fee. A row disappearing at the endpoint is therefore active and agrees with its singleton. Every lift of the prescribed output reads exactly one test of that row as one. If all disappearing rows form a suffix, [reverse that suffix](TriangleFree/BatchStack.lean), retaining a maximizing lift from the positive side at every step. The [reopened state](TriangleFree/BatchPop.lean) preserves the exact bound, the original paid tables and all faults with their signs.

Maintain a reserve $R$, initially the entire stored family. Each active row outside $R$ has an alternate maximizing assignment that is zero at that center, has a singleton at every other center and preserves all fixed target disagreements. [Every expiring row belongs to the reserve](TriangleFree/LiveReserve.lean). Absorbing a center strictly enlarges at least one of its tests. A later insertion cannot create a child below an earlier row. Thus [downward closure](TriangleFree/BatchLower.lean) persists when rows are added and when $R$ is intersected with the surviving family. An outside row cannot be absorbed by a disappearing row.

[The last segment](TriangleFree/BatchReplayMid.lean) can be chosen so each protected alternate maximizes at both ends. For each such assignment separately, [lift and reverse](TriangleFree/BatchTransport.lean) through all disappearing rows. Its exceptional center survives untouched. The resulting [alternate](TriangleFree/BatchCarry.lean) has the right targets and bits at the new root. This proves the reserve condition for [the opening](TriangleFree/BatchRestore.lean) whenever the indicated cut is available. If $H'$ remains, $R\cap H'$ is strictly smaller than $R$.

### Why changing the order is legitimate

A row can have zero fee while a later row still has positive fee. A chronological suffix then cannot be removed directly. We maintain a second history solely for expansion. At each [stored cut](TriangleFree/CertBase.lean), we retain the projection, original tests, frozen scores and reference signs. Multipliers at a cut must be legal and funded. For each passage the proof needs a signed integral correction of zero value. The passages may use different witnesses. An actual search step [provides these data](TriangleFree/CertStep.lean). [Compression](TriangleFree/CertBuild.lean), [rigidity](TriangleFree/CertRigid.lean) and [recovery](TriangleFree/CertRecoverStack.lean) work with these data alone.

Give a row its fee plus the fees of all its ancestors. When a group is absorbed, [its height](TriangleFree/CertHeight.lean) equals its frozen positive price plus the height of the absorbing row. Thus rows at the same height cannot absorb one another. Their [real visits are disjoint](TriangleFree/CertHeightTies.lean), even at a common gate. Rows are ordered by nonincreasing height.

Consider a maximal block at height $H>0$. Pull the terminal paid score back to the cut just before this block. Every later visit contributes a nonnegative fee times the output parity of its children. The [linear part](TriangleFree/CertBefore.lean) retains the prices on unused slots and adds the frozen differences. For any column touched in the block the sum of the incident bonuses is $H$. For every other column this sum is strictly less than $H$. These identities follow by [one round of accounting](TriangleFree/CertView.lean) and [induction over the suffix](TriangleFree/CertWind.lean). They include marks inherited through several absorptions.

For a real passage in the block, choose two [maximizing references](TriangleFree/CertReferences.lean) differing on its first child, with the outputs on the path through that passage all zero. Apply exchange before adding the parity bonuses. A partner outside the passage can lose at most the gain on the first branch. Maximality forces equality. The other branch must therefore start at another passage in the same block. Projecting the block would then give two words of equal stored value differing on precisely two fresh marks. [Free regularity](TriangleFree/ReorderChange.lean) excludes this. Consequently the partner is the second child. [The resulting pair](TriangleFree/CertTied.lean) works after **any** already projected subset of the block.

In particular it works at both cuts of an adjacent transposition. [Price transport](TriangleFree/CertAtPair.lean) and [fiber maxima](TriangleFree/CertPost.lean) identify the two new tables on their domains. The [swap](TriangleFree/CertContact.lean) preserves the terminal position and the decoding forest. Inducting over transpositions proves [closure under every permutation of the block](TriangleFree/CertResolution.lean).

On a price segment the row heights are affine. Each possible order is sorted on a closed set of times. At any positive tie, all sorted orders are available as soon as one is available. The [connectedness argument](TriangleFree/HeightOrder.lean) transports an available order to the endpoint, allowing simultaneous crossings and intervals of equality. At an expiration the rows of zero fee are active, so they have height zero. They now form a suffix. [Reverse it](TriangleFree/CertBatchStack.lean), restore the [protected alternates](TriangleFree/CertBatchCarry.lean), and [restart](TriangleFree/CertOrderOpening.lean) at the same bound. The surviving heights are unchanged because the deleted fees were zero.

### Termination and removal of perturbations

Write $N=nm$. Each phase removes at least two faulty incidences. Each release strictly decreases the reserve, which has size at most $N$ at the start of the phase. Each run uses at most $N$ contractions, and the rank gives at most $(2N+1)(N+1)$ price segments per layout. Thus the [complete search](TriangleFree/CertGlobal.lean) uses at most

$$
\left\lfloor N/2\right\rfloor (N+1)^2(2N+1)(N+1)
$$

price segments. This is a count of segments. It does not bound the bit complexity of finding witnesses, choosing perturbations or executing a segment.

The [terminal theorem](TriangleFree/LaminarDual.lean) applies for every independent real perturbation. Only finitely many assignments and row families of size at most $N$ can be returned. If every such choice failed at the original scores, one violating distribution for each choice would give a positive minimum violation. Changing every local score by at most $\varepsilon$ changes each objective by at most $n\varepsilon$. A sufficiently small perturbation would preserve every violation, a contradiction. [The finite limit](TriangleFree/BoundedDual.lean) therefore preserves the size bound and the tight tests.

To obtain actual rational multipliers, retain the rows tight at the resulting assignment and impose local optimality for every accepted word. [Rational elimination](TriangleFree/CertRateSolve.lean) records nonnegative combinations of these inequalities. In a putative contradiction, the port coefficients enforce wire agreement in the resulting changes, and the fee coefficients give the required row inequalities. [The bound on gains](TriangleFree/CertRateRows.lean) rules this out. [Extract the prices](TriangleFree/CertRates.lean) and delete zero fees. Complementary slackness now gives the [common certificate](TriangleFree/RationalCertificate.lean).

## Application to the graph problem

[Credit comparisons](TriangleFree/BatchComparison.lean) fix one gate system and an optimum at each covered nonnegative objective before the direction is chosen. Observations and credits may vary with the direction. Each observed nonaffine gate has to supply its local changes for every laminar family. The credits must dominate the objective on the direction. The laminar dual gives [nonpositive total credit](TriangleFree/CreditBound.lean). The star system supplies extension, and the ordinary comparison supplies the required data when the incumbent is optimal even with triangles allowed. The [new reduction](TriangleFree/ScenarioOutcome.lean) needs the general comparison only on one fixed degree profile at a time. The comparison in Release 71 addresses the larger system. Its last construction remains to be formalized.

## From the cone to optimization

Let $S$ be any finite family of binary words of length $m$, let $M$ belong to $S$, and let $w$ be a rational objective. This part works over the rationals. The cone of interest is

$$
D_M=\operatorname{cone}\{N-M:N\in S\}.
$$

Put $s_i=1-2M_i$. On the section $s\cdot y=1$, the oracle maximizes $w\cdot y$. For a positive optimum it can also test whether prescribed coordinates vanish on the optimal face. The algorithm adds at most one such equation per coordinate. Every positive term in a conic representation of the final point must attain the optimum after normalization. Since the summands have a common weak sign in each coordinate, each such term vanishes precisely on the accepted coordinates. Flipping the remaining bits therefore recovers a genuine maximizer of the gain per changed bit, even when the optimum face has positive dimension.

[Recovery](TriangleFree/Recovery.lean) proves this assertion. [Run](TriangleFree/Run.lean) stores the successive words as bit vectors and proves the equivalence of early stopping and a prescribed number of rounds. [Existence](TriangleFree/Existence.lean) provides an executable reference implementation for an **explicit** family $S$. It enumerates the words. Its unconditional correctness theorem is a specification check and carries no polynomial bound in the graph size.

## Number of rounds

The bound depends only on the number of edges. For $m=0$ no round is necessary. For $m>0$ the budget is

$$
T=m^2\min\{2m,4(\lfloor\log_2 m\rfloor+1)\}.
$$

Fix an optimum $X$. Every improving move earns at least the current gap divided by $m$. Summing this inequality over a block of $m$ rounds shows that the gap at least halves. Suppose it is still positive after $k=T/m$ blocks. The first $k$ sampled gaps, taken at the starts of the blocks, have distinct subset sums. Indeed each gap is larger than the sum of all later sampled gaps. In coordinate $e$ the vectors $X-M$ have either zero or one fixed sign, so their subset sums take at most $k+1$ values there. Thus $2^k\le(k+1)^m$, contradicting the choice of $k$.

The proof is in [Gap](TriangleFree/Gap.lean), [Digits](TriangleFree/Digits.lean), [Counting](TriangleFree/Counting.lean) and [Uniform](TriangleFree/Uniform.lean). The alternative theorem `run_best` uses the binary encoding length of the objective. Neither proof presupposes a known optimum as algorithm input.

## Interface to the graph proof

[Graph](TriangleFree/Graph.lean) uses numbered edges with ordered endpoints and an injective endpoint map. A feasible word selects a simple triangle-free subgraph of maximum degree two. The input graph has no degree bound. [Lift](TriangleFree/Lift.lean) describes a homogeneous rational matrix system with auxiliary variables. We append the elementary nonnegativity and degree rows tight at the incumbent. For each feasible incumbent, `Graph.Conditions` requires two proofs.

1. Every feasible word has an extension to a binary family with a fixed lift of the incumbent. Every indecomposable difference from this lift projects to an admissible direction. [Splitting](TriangleFree/Splitting.lean) derives the forward inclusion for the entire cone.
2. Whenever $M$ maximizes a nonnegative objective, every edge occurs in some optimum and every vertex is slack in some optimum, the objective is nonpositive on all projected directions. The optima witnessing these properties may differ. [Support](TriangleFree/Support.lean), [Graph](TriangleFree/Graph.lean) and [Deletion](TriangleFree/Deletion.lean) reduce the general implication to this case. [Separation](TriangleFree/Separation.lean) proves rational cone membership by eliminating the objective coordinates.

The hypotheses `geom` and `lp` in the final theorems record the geometric conditions and the correctness of the queries. [The concrete system](TriangleFree/StarSystem.lean) discharges the first requirement at every positive budget. The [profile refinement](TriangleFree/ScenarioExtension.lean) also discharges the first requirement and fixes the degree change for each individual comparison. The [general theorem](TriangleFree/FixedBudget.lean) now supplies the reverse inclusion for both systems at every budget at least 3391. [Factor](TriangleFree/Factor.lean) proves that adding $2(1+\sum_e |w_e|)$ to each edge weight gives either an optimal triangle-free 2-factor or a certificate of infeasibility in the form of a proof that no factor exists.

## License

The original sources in this archive are licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE). Dependencies retain their own terms.
