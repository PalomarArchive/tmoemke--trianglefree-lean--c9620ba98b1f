# The red square by simultaneous switching

Let $M,N$ be simple triangle-free 2-matchings in a finite simple graph, colored red and blue. A common edge has both colors. Within any union triangle, avoiding a monochromatic triangle means having at least one exclusively red side and at least one exclusively blue side. A splitting preserves the sum of the two edge indicator vectors, so every common edge remains common. Assume either of the following.

1. The pair is indecomposable in the family of all triangle-free 2-matchings. The only splittings into feasible words are the original one and its reversal. Degrees may differ.
2. The pair is the first copy of an indecomposable pair of feasible doubled words. Here in each color both layers are triangle-free simple 2-matchings. Two distinguishable slack links join the two copies of each vertex. A selected slack link contributes one to the degree at both ends. With these links each site has degree two in each color. The only triangle restrictions are within the ordinary layers. Indecomposability means that the only feasible splittings preserving the multiplicities of all ordinary edges and both individual slack links at each vertex are the original one and its reversal.

We use neither optimality nor any restriction on the second layers beyond these hypotheses.

**Square assertion.** Let $u,A,v,B,i$ be five distinct vertices. Suppose $uAvBu$ is a red four-cycle, $ui,vi$ are blue, and $uv$ is absent from both colors. Then each of $u,v$ has exactly one common edge of the red square. Neither $ui$ nor $vi$ lies in any triangle of the union.

This proof uses the simultaneous switching theorem in `TriangleFree.Graph.conformal_partition`. The finite case analysis below requires no computer verification. An independent enumerator is included for checking the cases. The geometric assertion itself has not been formalized in Lean.

## An exterior pairing

In case 1 add one dummy incidence per missing unit of each color at each vertex to raise the total degrees to two in each color. We discard them after switching. In case 2 include the slack links in the degrees. In case 1 we call the ordinary graph the first layer. A core consists of the ordinary edges of the first-layer union induced by a vertex set $H$. All other edges and any dummy incidences form the exterior. In case 2 every second-layer site is outside $H$, including the copies of vertices in $H$. Suppose all exterior incidences at each vertex of $H$ have the same color there, possibly different colors at different vertices. Call these incidences the units at $H$. Dummy incidences and slack links count as units whenever they occur there.

**Pairing claim.** There is a pairing of all units such that for any subset of the pairs we can switch exactly the exterior incidences at $H$ belonging to this subset. The exterior switching preserves both degrees outside $H$, preserves all edge multiplicities and creates no monochromatic triangle entirely in the exterior.

To prove this claim, delete the core edges from both colors. Apply `Graph.conformal_partition` with all triangles prescribed to the remaining ordinary edges of the first layer, and independently to the second layer if present. The hypotheses hold since deleting edges cannot raise a degree or create a triangle. Its parts partition the exclusive edges. The red degree change for switching one part is the negative of its summed `edgeShift` with red as the first color. It is integral with sum of absolute values at most two by `Forest.Step`. Every union of parts can be switched while avoiding monochromatic triangles in each ordinary layer. Treat each exclusive slack link or dummy as a separate part. Common links do not move.

Give each part signed ends for its net change of red degree at the sites. At a core vertex these ends correspond individually to the actual exterior incidences of this part, because they all have the same sign there. Elsewhere the total at a site is zero because switching every part interchanges the two colors, both of degree two there. Cancel opposite ends in pairs there, joining the corresponding parts. A connected component on $h$ parts has at most two ends left, since it starts with at most $2h$ and uses at least $h-1$ joins. Ignore components with zero remaining ends and pair the one-end components arbitrarily. This is possible because the total number of units is even, being the sum of $4-d_H(w)$ on $H$, with $d_H$ counting a common edge twice. Each resulting group supplies a pair and distinct groups use disjoint parts. Switching those groups proves the claim.

For each $w\in H$ the required red core degree after a switch is

$$2-\#\{\text{red exterior units at }w\text{ after switching}\}.$$

Restoring this degree restores the blue degree too, by preservation of all multiplicities. At each $w$ the units originally have just one color, so the new red core degree determines exactly how many of them switched. A nonempty proper subset of pairs therefore forces a red core degree vector different from both the original and its reversal. This remains true when the dummies in case 1 are discarded, since all core edges are ordinary. Consequently any recoloring completing such a switch and avoiding monochromatic triangles gives a contradiction. All switches below start from the original pair. They are alternatives, never consecutive modifications.

Since the core is induced, a triangle using both core and exterior edges has exactly one core edge $pq$. Its two other edges are units at $p,q$ with the same outside endpoint. We call such units linked. Dummies and slack links have no such links. Besides checking degrees, multiplicities and internal triangles, it therefore suffices to check for a crossing conflict. Such a conflict occurs exactly when the two linked units have the same color after switching and $pq$ has that color as well.

## The five vertices

Suppose one hub, say $u$, has no common side. The other hub $v$ has at most one because $vi$ is blue. Relabel $A,B$ so its possible common side is $vA$. Start with $H=\{u,v,A,B,i\}$. All four square vertices are red saturated and $i$ is blue saturated. Thus $iA,iB$ are absent, and the only possible further edge is the blue diagonal $AB$. The spokes $ui,vi$ are exclusively blue. In the table $[E]$ equals one when $E$ holds and zero otherwise. The exterior units are as follows.

| Vertex | Color | Number of units |
| --- | --- | ---: |
| $u$ | blue | 1 |
| $v$ | blue | 1 if $vA$ is exclusive, 0 otherwise |
| $A$ | blue | $2-[vA\text{ common}]-[AB\text{ present}]$ |
| $B$ | blue | $2-[AB\text{ present}]$ |
| $i$ | red | 2 |

Write $Q$ for the units at $A,B$. Each hub unit is linked to at most one member of $Q$, and no member of $Q$ is linked to both hub units. Both conclusions follow from the original blue degree bound at their common outside endpoint. Each hub unit is also linked to at most one unit at $i$ by simplicity. If $AB$ is present, no units at $A,B$ are linked to each other, since that would have been a blue triangle. These are all possible links.

Fix a pairing as in the claim. There are four, six or eight units, so switching a single pair is always nonempty and proper. Whenever a hub unit is paired to a unit at $C\in\{A,B\}$, switch this pair alone and make the side joining the hub to $C$ blue instead of red. This side is exclusive, since a hub incident with a common side has no unit. Precisely the two required red core degrees decrease by one. At the changed hub, the exterior unit is now red, while all units at the other endpoint of its remaining red side are blue. At the other hub the unit, if present, is still blue and neither its red sides nor its blue spoke can cause a conflict since all units at $i$ are still red. A hub on a common side has no unit and thus no crossing conflict. The diagonal, if present, leaves both internal triangles mixed. This gives a third splitting. Henceforth no such pair occurs.

## No common side

The unit at $u$ is paired with the unit at $v$ or one at $i$. Call this pair $P$. If a pair $D$ lies entirely in $Q$, switch $P,D$. At least one pair remains unswitched, as there are at least six units.

Keep both spokes blue if $P$ meets $v$. Otherwise make $vi$ red and keep $ui$ blue. Their colors differ from the new colors of the units at their respective hubs, so neither causes a crossing conflict. Each hub now needs one red square side. Leave $AB$ blue when present.

* If the two units of $D$ are at the same vertex, say $A$, then $AB$ is absent. Make $uA,vA$ blue and keep $uB,vB$ red. Both units at $A$ are now red, both at $B$ blue. This gives the required degrees and no crossing conflict.
* Otherwise choose a red perfect matching of the square and color its other two sides blue. This gives the required degrees, and each internal triangle has both colors. If $P$ meets $v$, both hub units are now red. Each hub forbids at most one red side, and the two hubs cannot both forbid the same endpoint. Indeed only one unit at each of $A,B$ was switched and it cannot be linked to both hubs. If two sides are forbidden, they therefore form one perfect matching and we take the other. With at most one forbidden side a matching is immediate.
* In the remaining mixed case $P$ meets $i$. The unit at $u$ is red and the one at $v$ blue. If $AB$ is present, both units in $Q$ are now red, so only $u$ can forbid a side of the matching. If $AB$ is absent, four units lie in $Q$ and the two units outside $Q$ left after taking $P$ are one at $i$ and one at $v$. They must be paired to each other because $v$ cannot be paired into $Q$. We thus have two pairs entirely in $Q$. A same-vertex pair is already handled. With two mixed pairs, choose $D$ avoiding the possible unit linked to the unit at $u$. This leaves no restriction at $u$ and at most one at $v$. A forbidden blue side at $v$ is avoided by making that side red.

If there is no pair within $Q$, its only possible partners are the two units at $i$. Thus $|Q|=2$, so $AB$ is present, the two hub units are paired together and the two units at $i$ are paired separately to $A$ and $B$. Choose an $i$-unit not linked to both hubs. Such a unit exists because a hub has only one exterior incidence. Switch its pair, say with $A$. At the hub linked to that $i$-unit (either hub if neither is linked), change the spoke to red and the side to $A$ to blue. The other spoke cannot conflict with the switched $i$-unit and the newly blue side cannot conflict with the now red unit at $A$. Both internal triangles are mixed and all degrees are restored.

## One common side

Now $vA$ is common. The unit at $u$ is paired with one at $i$. Call this pair $P$. If $AB$ is present, switch $P$ only. Color $uB,vi,AB$ red, $uA,vB,ui$ blue, and retain the common $vA$. The exterior units at $u,B$ are now red and blue respectively. The two triangles are mixed and the spokes cannot conflict. The red degrees within the core, in order $u,v,A,B,i$, are $(1,2,2,2,1)$ as required.

Suppose $AB$ is absent. Of the three units in $Q$ two form a pair $D$, and the third is paired with the other $i$-unit. Switch $P,D$ and keep $vA$ common. Color $ui$ blue and $vi$ red, so neither spoke can conflict. If $D$ uses both $B$-units, make $uB,vB$ blue and leave $uA$ red. This works since the two $B$-units are now red and the $A$-unit blue. Otherwise $D$ uses $A$ and one $B$-unit. Make $uA,vB$ blue and leave $uB$ red, giving the required red core degrees $(1,2,1,1,1)$. The only possible conflict is on $uB$, and requires that the $B$-unit in $D$ is linked to the unit at $u$.

In that event switch **only** the remaining pair, the other $B$-unit and the other $i$-unit. In the original core change $vB$ to blue and $vi$ to red, leaving all other edges as they were. The red core degrees are $(2,2,2,1,1)$. Now the hub unit at $u$ is still blue. The only possible conflict is on $ui$, requiring the switched $i$-unit to be linked to the unit at $u$. For both alternatives to fail, the same unit at $u$ must therefore be linked to a $B$-unit and an $i$-unit. Its unique outside endpoint is a vertex $x$ with $ux,Bx$ blue and $ix$ red in the original pair.

## The sixth vertex

Enlarge the original induced core by $x$ and apply the pairing claim again. This new pairing need not be compatible with the earlier one. There is no $Ax$ since $x$ is blue saturated and $A$ red saturated. Both degrees of $v$ were already full. The new units are one blue at each of $A,B$ and one red at each of $i,x$. The only possible crossing triangle is on $Bx$. Indeed $ix$ is red and the units at $i,x$ cannot be linked because both were red.

Switch the pair containing the unit at $A$. Keep $vA$ common. All remaining edges not listed as red are blue.

| Partner | Red exclusive edges | Red core degrees in order $u,v,A,B,i,x$ |
| --- | --- | --- |
| $B$ | $uB,vi,ux$ | $(2,2,1,1,1,1)$ |
| $i$ | $uB,vB,ui,ix$ | $(2,2,1,2,2,1)$ |
| $x$ | $vB,ui,ux,Bx$ | $(2,2,1,2,1,2)$ |

Each row restores the required degrees and has an exclusively red side and an exclusively blue side on each of $uBx,uix$, the only internal triangles. The edge $Bx$ is respectively blue, blue, red, while the two exterior units there are respectively both red, mixed, both blue. No monochromatic triangle can occur. This proves the contradiction in the last case.

## Consequence

Each hub has exactly one common side by symmetry. Its only union neighbors are $A,B,i$, and neither $iA$ nor $iB$ exists. Thus $ui,vi$ cannot belong to any union triangle. This is the geometric singleton assertion.

On any transcript containing the three stars $u,v,i$, impose the common-side test whenever the red square, the two reported blue spokes and the absence of $uv$ hold. The red data are fixed. Every true indecomposable lift satisfies that test by the result just proved. In `TriangleFree/RedSquare.lean`, `Graph.squareClause_encode` transfers the common-side hypothesis to a transcript. `Graph.SquareClause.signs` derives both `newSingle` properties and opposite signs at $i$ using star agreement, coherence and `squareOK`. The clause is an additional test. The proof does not presume that the original `Screen` forces it for arbitrary local laws. It does not settle the book accounting or the entire uniform comparison.

## Independent check of the cases

Run `python3 -B -S verify_short_square.py`. The checker distinguishes the individual exterior units. Any actual exterior gives a partition by grouping ordinary units by outside endpoint and making each dummy or slack incidence a singleton. The checker enumerates all partitions consistent with simplicity, the initial degree bounds at each endpoint and the initial crossing triangles. Only the resulting linked pairs matter for completing a switch, so repeated link patterns can be merged. In the one-common-side case without $AB$, any outside group containing units at $u,B,i$ permits the six-vertex argument immediately. Twenty such endpoint partitions are deferred to the enlarged core, where every new pairing is tested independently.

For each remaining link pattern the checker tests every pairing and searches all nonempty proper subcollections and all multiplicity-preserving core colorings for a valid completion. It does not rely on the particular switches chosen in the proof.

| Common $vA$ | Diagonal $AB$ | Vertices | Link patterns | Pairings per pattern | Cases |
| --- | --- | ---: | ---: | ---: | ---: |
| No | No | 5 | 149 | 105 | 15,645 |
| No | Yes | 5 | 51 | 15 | 765 |
| Yes | No | 5 | 8 | 15 | 120 |
| Yes | Yes | 5 | 6 | 3 | 18 |
| Yes | No | 6 | 2 | 3 | 6 |

The total is 16,554. The checker verifies the finite case analysis. The exterior pairing claim and the reduction to these induced cores are proved above.
