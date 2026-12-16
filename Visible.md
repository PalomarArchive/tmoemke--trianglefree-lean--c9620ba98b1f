# Visible charges without a classification of components

This is a direct proof of the visible-choices Lemma in the comparison section of Release 58. It works for components of arbitrary order. It needs the bound of two visible pages through any edge, the privacy of the edges specified below, the marked-page rule and the stated properties of the reference matching. It uses neither the seven-vertex bound nor the exterior test. The choice on removed books is still a hand argument. Lean constructs the [retained pairs](TriangleFree/TurnRetainPath.lean) and preserves any compatible prescriptions confined to the removed edges. The [orientation](TriangleFree/TurnOrient.lean) works for every such rule. The marks and the prescriptions implementing the charges below remain open in Lean.

## Setting

Write $M$ for the old matching and $N$ for the comparison matching. Both have maximum degree two and avoid the prescribed triangles. Call an edge **red** if it is in $M\setminus N$, **blue** if it is in $N\setminus M$, and **common** if it is in both. A triangle is visible if all its edges belong to $M\cup N$. Consider the prescribed visible triangles. Each is an ordinary retained triangle, a centered page with two tree edges (partners) and a chord, or a leaf page with one tree edge and two spokes. Ordinary triangle edges, chords and leaf spokes belong to no other prescribed triangle. All these distinctions refer to the fixed sequence of replacements. An edge designated as a tree edge on several pages has the same book on each.

Fix a tree edge $e$ of a visible page. At most two prescribed visible pages contain $e$. Write $Q=Q_e>0$ and use the adjusted charges $D'_K$. The sum of the charges of **all** the prescribed visible pages on $e$ is at most $Q$, by the singleton and pair bounds.

We use the following reference facts from the replacement argument.

* An old centered chord has exactly one partner in $M$. A tree edge in $M$ has at most one old chord.
* At a blue tree edge with an old chord, if there is another visible prescribed page, both tips are complete in $M$. A complete centered tip uses the chord and the other partner, and a complete leaf uses both spokes. The charges on the visible pages sum to $Q$ in the presence of an old chord, by the reference credit identity. This includes the case of just one such page, when its charge equals $Q$.

For a centered page with $e=uv$, $f=ui$ and chord $g=vi$, mark $(e,g)$ when two distinct leaf spokes of the book on $e$ at $u$ occur in the union. The mark may involve invisible leaves. Define the mark on $f$ in the same way. All marks use the original two matchings and are held fixed throughout.

For a choice $X$ of the edges on the prescribed visible pages at $e$, write $h=[e\in X]$, let $C$ count the selected visible chords at $e$, and let $d$ sum the charges of the complete visible leaves there. With $p=(h+C)\bmod 2$, put
$$
J_e(X)=\frac{Q}{2}(C-h+p)-pd .
$$
Replace this value by zero if $h=0$, $C=1$, the sole selected visible chord $g$ is marked at $e$ and the other partner is absent from $X$. Write $R_e=J_e(M)$, equal to the sum of the charges of old chords assigned to $e$ as their missing partner, restricting to visible pages. For a blue $e$ all old chords on it are visible because their other partners are in $M$. For a common or red $e$, $R_e=0$.

## Claim

In each visible component choose disjoint turns of opposite exclusive colors at vertices, covering all retained ordinary visible triangles. Assign each visible chord in $N$ to a partner outside $N$. Let $I_e$ be the sum of the charges so assigned to $e$. For each book partition the exclusive changes of its prescribed visible pages, including its tree edge when exclusive, into nonempty blocks. Require that a chosen turn whose two edges are among those changes lies within one block, and that each individual block flip from $M$ respects both hub degree bounds in this restricted graph. Then, simultaneously for every such partition at every book,
$$
\sum_B \big(J_e(M\triangle B)-R_e\big)\ \ge\ I_e-R_e .
$$
The choices precede the partitions. The constructions and the charge estimate are local to the visible component and the incident stars used for marks.

## Choosing the turns

On a retained ordinary triangle choose any pair of opposite exclusive colors. Both colors occur exclusively somewhere since neither matching contains the whole triangle. The two edges meet, and we pair them there.

A mark fills all four incidences at the common endpoint $u$ with $e,f$ and the two private leaf spokes of the marked book. In particular both partners are exclusive, and at most one is marked. Any other prescribed visible page on either partner would need one further incidence at $u$. Its only possibilities are the two private spokes, so this page can only be a leaf of the marked book. In particular neither partner belongs to a second visible centered page. Whenever the partners of a marked page have opposite colors, pair them at $u$.

Assign each visible chord in $N$ to a missing partner in $N$, which exists by avoidance. Each available partner is red by visibility. If there are two choices take an unmarked one, breaking any remaining tie in a fixed order.

Now use the following additional turns at each book.

1. For a **common** tree edge, pair the two spokes of each visible leaf at its tip. These spokes must have opposite exclusive colors since both matchings avoid the leaf.
2. For a **red** tree edge with an assignment, select just one of its assigned chords. If this chord is blue, pair it with the tree edge at the endpoint they share. If it is common, no additional turn is needed.
3. For a **red** tree edge without an assignment, protect every visible leaf against completion while the tree edge stays present. Pair any red and blue spokes of the same leaf at their tip. For each remaining leaf, pair the tree edge with one blue spoke at its hub. Indeed the remaining possibilities are two blue spokes or a blue spoke and a common one, since $M$ contains the tree edge and avoids that triangle.
4. For a **blue** tree edge with exactly one old visible chord, pair that chord with the tree edge at their shared endpoint if the chord is red. If there are two old chords no additional turn is needed. If there is no old chord, protect every visible leaf against completion while the tree edge is inserted. Pair red and blue spokes of the same leaf at their tip. For each remaining leaf, pair the tree edge with one red spoke at its hub. A red spoke exists since $N$ contains the tree edge and avoids that triangle.

### Compatibility

Distinct books use distinct tree edges. The turns using a chord in rule 2 use only its assigned partner. A red chord in rule 4 has only one blue partner, since it has exactly one old partner. Thus the chord turns do not compete. Leaf spokes and ordinary triangle edges are private.

In rules 3 and 4, whenever two leaves require the two endpoints of a tree edge, choose different endpoints. A leaf with both spokes available allows either choice. If both leaves force the same endpoint, both spokes at the other endpoint are common. This would give degree at least three there, counting the tree edge in $M$ for rule 3 or in $N$ for rule 4.

It remains to check the prior turn pairing opposite partners on a marked page. It uses the common endpoint $u$, whereas every chord turn of that page uses an outer endpoint. There are no other visible centered pages through either partner. Only the marked book can have another visible leaf, and there is room for at most one such page. Thus the two-leaf case in rule 4 cannot compete with the prior turn. In rule 3 suppose the red marked edge $e$ has no assignment. The other partner $f$ is blue. If the chord were in $N$, it would have to be assigned to $e$. Hence it is red. The outer endpoint $v$ is red-saturated by $e$ and the chord. The spoke of a visible leaf at $v$ must therefore be blue, so any required turn on $e$ can use $v$. Symmetrically, in rule 4 if the blue marked edge has no old chord, the chord is blue and the outer endpoint is saturated in $N$. The spoke there is red, so this endpoint is available. This concludes the compatibility proof.

Complete the chosen turns to any maximal collection of disjoint opposite-color turns if desired. This can only restrict the set of permitted partitions.

## Proof of the charge estimate

For the unmodified formula the following identities are useful.
$$
J_e(X)=
\begin{cases}
Q\lfloor C/2\rfloor-[C\ \mathrm{even}]\,d & h=1,\\
Q\lceil C/2\rceil-[C\ \mathrm{odd}]\,d & h=0.
\end{cases}
$$
In the second line the marked exception can replace the result by zero only for $C=1$. Thus every block with $h=0$ contributes a nonnegative amount and every block with $h=1$ contributes at least $-d$.

**Common tree edge.** No chord is assigned to it and $R_e=0$. Each leaf has a turn at the tip, so it remains incomplete in every block. The claim follows from the first line.

**Red tree edge.** Here $R_e=0$. A visible leaf can be complete in at most one block because at least one of its spokes is blue. If the edge has no assignment, rule 3 makes each leaf incomplete in every block retaining the edge. All blocks therefore contribute nonnegative amounts.

Otherwise consider the unique block removing the tree edge. Its selected chord from rule 2 is present, either because it is common or because it is paired with the tree edge. If it is the sole selected chord and is marked at $e$, its other partner must be blue. Indeed a common partner is excluded by the mark, and two red partners would have led to assignment at the unmarked partner. The blue partner is inserted in this same block by the marked-page turn. Thus the marked exception cannot apply, and this block contributes at least $Q-d$. Every other block contributes at least minus its own sum of completed leaf charges. Summing and using the single occurrence of each completed leaf gives at least
$$
Q-\sum_{\text{visible leaves }L\text{ at }e} D'_L\ \ge\ I_e .
$$
This is why only one assigned chord needs a turn. In particular there is no need to protect each leaf separately when there is an assignment.

**Blue tree edge.** No chord is assigned to it. Write $b$ for the number of blocks and call the unique block inserting $e$ the insertion block. We must show that their values sum to at least $(b-1)R_e$. Let $c$ count the old visible chords.

* If $c=0$, then $R_e=0$. Rule 4 prevents every visible leaf from being complete in the insertion block. Thus the insertion block has no deduction and the other blocks contribute nonnegative amounts.
* If $c=2$, both visible pages have old chords and $R_e=Q$. No leaf is visible and neither page is marked at $e$. In fact both hubs are saturated by the old square, leaving no old leaf incidence, and $e\in N$ leaves room for at most one new leaf spoke at either hub. The insertion block gives $Q$ if both chords remain and zero otherwise. Any other block gives $Q$ unless it removes both chords. At most one block can have value zero, as required.
* Suppose $c=1$, and denote the old visible chord by $g$. Either this page is the only visible one on the edge, or the second visible page is a complete old leaf. Let $d_0$ be the charge of that leaf, or zero when absent. In either case $R_e=Q-d_0$. Every block other than insertion retains $g$, since $g$ is common or paired with $e$. The marked exception cannot apply. If the page is marked at $e$, its other partner is old and exclusive, hence paired with $e$ and retained in this block. Every such block therefore contributes at least $Q-d_0$. The insertion block gives zero if $g$ is common, and otherwise at least $-d_0$. A negative value requires that the old leaf remain complete. Since $N$ avoids the triangle, some other block then removes a spoke of this leaf. That block contributes $Q$, covering the entire loss $d_0$.

This proves the claim. In the last case the compensation may use a different block than the one paying the cost. No relation between partitions at different books has been used.
