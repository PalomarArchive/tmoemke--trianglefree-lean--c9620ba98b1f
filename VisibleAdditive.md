# Fixed credits for individual changes in a book

The direct visible turns and the red and blue transfers admit a stronger comparison. Before the laminar family or its grouping is known we can assign a scalar credit to every individual change. Each permitted block pays the sum of its credits separately. The credits depend on the two matchings and the fixed reference data, but do not depend on other blocks in the partition. This gives the additive hypothesis of `Trails.pays_of_additive` in the Lean package. The argument here is mathematical and has not been formalized in Lean.

Use the notation of the comparison in Release 58. The book on $e$ has budget $Q=Q_e$, old charge $R=R_e=G_e(M)$, new assigned charge $I=I_e$, and received charges less sent charges $H=H_e$. Let $B$ be any set of its changes formed from whole directed trails, using at most two exposed ends at each terminal and opposite signs if there are two. We allow a single closed trail with no exposed ends. The usual turn and slot rules give the two hub degree bounds after flipping $B$. Each change belongs to one trail.

We will specify numbers $\alpha(s)$ on the changes at the book, initially zero. All assignments of numbers below are additions to their previous values. The goals are
$$
G_e(M\triangle B)-R\ \ge\ \sum_{s\in B}\alpha(s),\qquad
\sum_s\alpha(s)\ \ge\ I-R+H.
$$
Only the first estimate involves $B$.

## Visible case

Suppose $e\in M\cup N$, excluding the special transfer receivers handled below. Use the turns of the direct visible-choices proof with the following optional refinement. If $e$ is blue with two old chords and at least one disappears, pair $e$ with one fixed disappearing chord. This is compatible. The two visible pages are centered with complete old tips. There is no mark at $e$ since no old leaf spoke can be at either hub and $e\in N$ leaves room for at most one new spoke per hub. Nor can an opposite partner be marked on either page, since the other centered page would then require a further incidence at their common hub outside the two private spokes of the marked book. A disappearing chord is red and has a unique blue partner. It is not used by any other chord turn.

Compute $J_e$ on the visible changes. The restriction inequality in Release 58 gives $G_e\ge J_e$ and $R=J_e(M)$. In this case $H=0$ and all charges assigned to $e$ are visible. We therefore only need the following checks on $J_e$.

* For a common edge, or a red edge with no assignment, leave all numbers zero. The leaf-protecting turns give $J_e\ge0=R$.
* For a red edge with an assignment, put $+Q$ on removal of $e$. For each visible leaf choose a fixed new spoke and put minus its charge there. If $B$ removes $e$, the selected chord of the direct construction is present and the marked exception cannot apply. This gives at least $Q$ before leaf deductions. Otherwise we get at least zero before deductions. Every completed leaf requires its designated insertion in $B$. The total credit is $Q$ less all visible leaf charges, at least $I$ by the adjusted pair bound. Here $R=0$.
* At a blue edge with no old chord leave all numbers zero. The protective turns on leaves give $J_e\ge0=R$. For an empty blue book with the special convention omitting partners and not joining hub ends, use the direct empty-book estimate below instead.
* At a blue edge with two old chords put $-Q$ on insertion of $e$. There is no leaf deduction or marked exception and $R=Q$. If $B$ does not insert $e$, at least one old chord remains by the extra turn or by common membership. Hence $J_e=Q$. Otherwise $J_e\ge0$ suffices.
* At a blue edge with one old chord $g$, let $d$ be the charge of the other complete old leaf, or zero when absent. We have $R=Q-d$. If $g$ is common put $-R$ on insertion of $e$. That insertion gives $J_e=0$. Without the insertion the other partner of $g$ stays present whenever needed for a mark, so $J_e\ge Q-d$.
* In the same one-chord case with $g$ disappearing, put $-Q$ on insertion of $e$. If the old leaf exists choose one fixed disappearing spoke of that leaf and put $+d$ there. Let $z$ indicate insertion of $e$ in $B$ and let $y$ indicate removal of the designated spoke, using $y=0$ when absent. The marked exception is excluded by the partner turn, and the turn between $e$ and $g$ gives the selected chord count $1-z$. Thus
$$
J_e(M\triangle B)\ \ge\ Q(1-z)-d(1-y).
$$
Subtracting $R$ gives exactly the desired bound $-Qz+dy$. The sum of the numbers is $-Q+d=-R$.

## Missing in both colors

For $e\notin M\cup N$, put $-D'_g$ on the removal of each disappearing old chord $g$. Put $+D'_g$ on the insertion of each assigned new chord. For each old transfer sent to $f$, put $-D'_g$ on removal of $f$. For each new transfer sent to $f$, put $-D'_g$ on insertion of $g$ itself. This cancels that insertion's positive entry. The common invisible chords keep their original assignments, hence the total is $I-R+H$.

Indeed in a nonoverloaded block the book can pay for every selected chord. Count the old ones retained and the assigned new ones inserted, then subtract $R$. In an overload precisely one chord can lose its charge. An old loss requires removal of its other partner $f$ in the block and the old transfer conditions, as in the red-transfer proof. A loss on an assigned new chord in a book with an old square requires insertion of the new chord in the block and the new transfer conditions. With both partners missing in both colors an assigned new chord goes to a book with neither old chord nor old leaf spoke. There the three unpaired ends at one terminal required by an overload are impossible by simplicity. A single centered page with no leaf cannot overload. This proves the block estimate in every case.

## Receivers

At an old transfer receiver $f$ put $+Q_f$ on removal of $f$ and, for each visible leaf of $f$, minus its charge on a fixed new spoke. The red-transfer rule leaves the end of $f$ at the indicated hub unpaired. The block removing $f$ therefore keeps the old chord and earns at least $Q_f$ before deductions. Each deduction requires the designated new spoke. There is at most one visible page and its charge together with the transfer costs at most $Q_f$, as required. Here $R_f=0$.

At any empty blue book $f$ put $+D'_g$ on insertion of each chord $g$ whose new transfer is received there. Such an insertion is separated from $f$ by the equal signs on the two exposed ends. If the block contains any credited insertion, it earns at least $Q_f$ and the total of all credited insertions is at most $Q_f$. All other blocks give nonnegative amounts. There are no deductions, $R_f=I_f=0$, and the estimate also applies if no transfer is received.

## From the scalar bound to a terminal witness

At the reference the maximum book value for its given terminal word equals $F_e^0(M)-Q_e(C_e(M)-h_e(M))/2+R_e$. To see why maximality on the whole fiber holds, the forward choices from the original optimum attain that expression at each book by tightness of the sum of the forward bounds. A better internal choice in a single book with that same terminal word would preserve all outside constraints and increase the total above the upper bound for the replacement. Thus the comparison is relative to the actual maximum for the reference word.

For each changed edge $s$ add the change of its linear contribution to $F_e^0-Q_e(C_e-h_e)/2$ to $\alpha(s)$. Specifically use the adjusted spoke weight without bonus for a leaf spoke, $Q_e/2$ for the tree edge, $-Q_e/2$ for a chord and zero for an auxiliary partner, with the coefficient negated on removals. Sum these numbers along each directed trail to obtain its cost. By equality at the reference and the local book estimate, the value increase of the book on a block of trails is at least the sum of their costs.

A closed trail has nonpositive cost since its terminal word does not change. Omitting all such costs can therefore only increase the sum of the remaining costs. This gives an additive certificate for the trails with terminals, of total credit at least
$$
\Delta F_e^0-\frac{Q_e}{2}\Delta(C_e-h_e)+I_e-R_e+H_e .
$$
No common grouping across books or matching of compensation blocks is required.
