# A finite proof of the square and singleton assertion

## Statement

Let $M,N$ be simple triangle-free 2-matchings in a finite simple graph, colored red and blue. A common edge has both colors. A splitting preserves the sum of the two incidence vectors, so every common edge remains common. Assume either of the following.

1. The pair is indecomposable in the family of all triangle-free 2-matchings. In other words, the only splittings into feasible words are the original one and its reversal.
2. The pair is the first copy of an indecomposable pair of feasible doubled words. Here each layer consists of a triangle-free simple 2-matching, there are two distinguishable slack links per original vertex between the copies, and in each color the degree including the slack links is exactly two at each site.

The first case allows unequal degrees and the second allows arbitrary second layers satisfying these conditions. No assumption on optimality, weights, adjacency of a polytope, or a particular choice of the canonical lift is required.

**Square assertion.** Let $u,A,v,B,i$ be five distinct vertices. Suppose $uAvBu$ is a red four-cycle, $ui,vi$ are blue, and $uv$ is absent from both colors. Then each of $u,v$ has exactly one common edge of the red square. Neither $ui$ nor $vi$ lies in any triangle of the union. They are singleton components under edge sharing of visible triangles.

This is a computer-assisted proof using the previously proved simultaneous switching theorem and the standalone standard-library checker `verify_square.py`. The finite calculation and the reduction below have not been formalized in Lean.

## Reduction to a core with eight or fewer free incidences

Each of the hubs $u,v$ is incident to at most one common square edge, since it already has a blue edge to $i$. Suppose one has none, say $u$. Up to swapping $A,B$, either no square edge is common or just $vA$ is common. The two edges to $i$ cannot be red by the degree bound.

Start with these six edges, retaining all their colors. Repeatedly add all missing sides of a triangle of the first-copy union that has at least one side already in the current graph $C$. Stop when no such triangle remains. The graph is finite and each step adds an edge. In particular every first-copy union triangle meeting $C$ in an edge is now wholly in $C$. Each vertex of $C$ has at least two incident edges. A newly introduced vertex comes with two edges. Counting a common edge twice, let $d_C$ denote the total degree. Then

$$\sum_{v\in V(C)}(4-d_C(v))\le 8.$$

Initially the sum is eight or six. It cannot increase when we add edges between existing vertices or add a new vertex with at least two incidences. Once $d_C(v)=4$, the vertex is saturated in both colors and no new edge can touch it. Call the other vertices of $C$ the boundary. There are at most eight boundary vertices. The same bound holds at every intermediate step. It does not impose a bound on the number of saturated vertices.

## Necessary conditions at closure

Write $R,B'$ for the red and blue degree vectors in $C$ on the boundary. On the interior each is identically two. For a boundary vector $q$, let $A(q)$ count the recolorings of the edges of $C$ that keep the common edges and the multiplicities, avoid monochromatic triangles, respect the degree bounds and have red degrees $q$ on the boundary. In any such recoloring, the blue degrees are determined by the red degrees. A recoloring with red degrees $R$ can keep the whole exterior unchanged. Thus

$$ A(R)\le 1+[R=B'].$$

Indeed at most the original coloring and its reversal are possible. Even when $R=B'$ we allow two here, which only weakens the test.

For the other test, give vertex $v$ exactly $|R_v-B'_v|$ formal units of sign $\operatorname{sgn}(B'_v-R_v)$. There are at most eight units since $|r-b|\le 4-r-b$ for $0\le r,b\le 2$. Their total number is even by the two degree sums. We prove that **some pairing of the units has the following property**. For every nonempty proper subcollection $F$ of its pairs, write $s_F$ for the sum of the signed units in these pairs as a vector. Then

$$ A(R+s_F)=0. $$

To see this, remove the edges of the closed core in the first copy from both colors. On the remaining ordinary edges use `TriangleFree.Graph.conformal_partition` in `ShiftConformal.lean`, with all triangles prescribed. In the doubled case apply it independently also to the second copy and take every exclusive slack link as its own part. In the single-copy case, at each vertex add formal dummy incidences to bring each color to degree two, one dummy per missing unit, each dummy its own part. They are discarded at the end. Common edges never change. Switching any subcollection of the parts preserves triangle avoidance in the exterior and the two-color multiplicity of each edge.

Represent each part by signed unit ends equal to its contribution to the change of exterior red degrees when switched, using the negative of the red-minus-blue difference. Every ordinary part has at most two such ends by the switching theorem, and the same is true of a slack link or dummy. The total vector of these ends is $R-B'$ on the first-copy boundary and zero elsewhere, since the total degree including the core in each color is two. Cancel opposite ends at each site until only one sign remains there. Join two parts for every cancellation, allowing cancellation within a part. The components of the resulting multigraph have at most two unpaired ends each. Indeed a component on $h$ parts uses at least $h-1$ joins and started with at most $2h$ ends. Ignore components with no unpaired ends and join the one-end components arbitrarily in pairs. This last operation is possible by evenness of the total.

Each resulting group has two residual ends. Negating them gives one pair of the formal units above. These groups are disjoint, so any subcollection can be switched on the exterior. After switching the groups indexed by $F$, the exterior red degree change is $-s_F$. If $A(R+s_F)>0$, use the corresponding recoloring inside. All sites again have the required degree in both colors, including dummies if used. No monochromatic triangle can straddle the closure, because every selected edge remains in the original union. Dropping dummies yields a feasible splitting in the single-copy case. Since at each boundary vertex the formal units all have the same sign, a nonempty proper subcollection gives $R+s_F$ different from both $R$ and $B'$. This splitting cannot be either of the two allowed ones. This proves the claimed necessary condition.

The argument needs the simultaneous guarantee for all subcollections. Testing just one pair at a time loses information. For example, on the bare six-edge core with no common edge, pair the two units at each of $A,B,i$ internally, and pair the remaining units of $u,v$ together. Switching just one pair cannot be completed. A successful subcollection is the pair at $A$ together with the pair at $i$, as one sees by swapping the two red edges through $A$ against the two blue edges through $i$.

## Exact finite computation

A signature consists of the red and blue boundary degrees, the colors of the edges with both ends on the boundary, and three flags for every boundary pair. The flags record whether any two-edge path joins the pair, whether an all-red path does so, and whether an all-blue path does so. The middle vertex may already have been forgotten. A state consists of the actual signature, the multiset of signatures of all admissible recolorings with multiplicities capped at three, and the forbidden pair $uv$ as long as both vertices remain on the boundary. Remembering just one endpoint after the other has been forgotten is harmless.

The checker starts from the two six-edge cores and all colorings of their exclusive edges. At each step it tries every way of adding a triangle sharing an edge.

- If one edge is missing, its ends are boundary vertices. The path flag detects the two present sides even if their common endpoint was forgotten.
- If two edges are missing, their common vertex is on the boundary or is fresh, and the old side has both ends on the boundary. These choices exhaust the possibilities. The forbidden edge $uv$ is excluded.

For each actual color choice of the new edges, keep precisely the admissible extensions. For each old recoloring try both colors on every new exclusive edge and preserve all common edges. Insert one edge at a time. An insertion creates a monochromatic triangle exactly when its color intersects the stored path colors of its endpoints. No earlier edge can join a forgotten vertex to the fresh vertex, and a forgotten vertex can never be an endpoint of an insertion. Every newly formed two-edge path between surviving boundary vertices uses the inserted edge and an old boundary edge. Consequently the signature updates are exact. After the insertion sequence discard all saturated vertices from the boundary but retain the flags between surviving vertices. A vertex saturated in the actual coloring is saturated in every valid recoloring because its total multiplicity is four.

Every recoloring of an enlarged core restricts to a unique old coloring. Distinct extensions cannot merge as actual colorings. It is therefore exact to add multiplicities on equal signatures and cap at three throughout, since future choices depend only on the signature and the tests compare counts to zero, one or two. The function `rename` applies an explicit simultaneous permutation to the boundary labels. States identified this way have identical tests and extensions up to relabeling.

There are finitely many signatures on at most eight vertices and hence finitely many states. The checker visits each reached state once and tests what would happen if the core were closed there. Crucially, a failed closure test does **not** prevent further growth. By induction on the number of growth steps every possible closed core is represented.

The function `test_closed` first counts the recolorings at $R$. Otherwise it recursively pairs the remaining signed units, trying every possible partner of the first remaining unit. Copies at the same site are indistinguishable. At each stage it retains every degree vector obtained by subsets of the already chosen pairs, including the empty subset. A new vector distinct from $B'$ with a legal coloring rules out that partial pairing, since it comes from a nonempty proper subcollection. If any pairing survives the program fails.

Run `python3 -B -S verify_square.py` with assertions enabled. The successful run gives

| Initial square | States | Same-degree recoloring | No surviving pairing |
| --- | ---: | ---: | ---: |
| No common edge | 1,210 | 1,167 | 43 |
| Only $vA$ common | 120 | 99 | 21 |

This rules out both cases and proves the common-edge assertion.

## Consequence for the star tests

The union neighbors of $u$ belong to $\{A,B,i\}$, since one square edge is common and the only other blue edge is $ui$. The same holds for $v$. Neither $iA$ nor $iB$ can be present in red because the square saturates $A,B$, or in blue because $ui,vi$ saturate $i$. Hence no union triangle contains either of the new edges. This is the geometric singleton assertion used before applying the opposite-sign rule.

For genuine indecomposable pairs, this covers `Graph.targeted_lift` in both degree cases and the arbitrary indecomposable doubled extensions used by `Graph.system_labels`. For a local law a separate bounded test is justified. On a transcript containing $u,v,i$, if the square is red, the two edges through $i$ are reported in blue and $uv$ is absent from both colors, require one common square edge at each hub. All red data are fixed. The three blue stars suffice. A genuine lift passes this extra test by the result above. On such a transcript, star agreement and degree bounds give the same neighbor argument, so both new edges satisfy `Graph.newSingle` in `NetSquareBase.lean` and `Graph.squareOK` gives opposite signs at $i$. The augmentation is a strengthening of `Screen`. The present result does not assume that arbitrary laws for the earlier screen already pass it. It does not establish the book accounting or the entire uniform comparison.
