# Paying for a book with one affine function

We use the notation of the [comparison](COMPARISON.md#the-book-witness).
A block consists of whole directed trails, with at most one start and
one end at each terminal. Its hybrid $X$ is obtained by flipping just
those changes in the reference matching $M$. Write $X_j$ for the
indicator of edge $j$. The second matching $N$ is the report on the
part read. Both matchings have maximum degree two and avoid the
prescribed triangles. A red edge belongs only to $M$, a blue edge only
to $N$. A page is visible if all its edges belong to their union.

The difficulty is that the two books using a chord may group changes
differently. We choose an affine function $A_e$ of the edge indicators
**before** grouping the changes in the book on $e$. We will show

$$
 A_e(M)=R_e,\qquad A_e(N)\ge I_e+H_e,\qquad A_e(X)\le G_e(X)
 \quad\text{for every allowed block.}
$$

Here $R_e=G_e(M)$ is the old charge, $I_e$ the sum of the charges of
the chords assigned to $e$ in $N$, and $H_e$ the amount received less
the amount sent. Each page has adjusted charge $D_K\ge0$. At any tree
edge $e$, a single page or two distinct pages cost at most $Q_e$.

Why affine? Give a change on edge $j$ its coefficient in $A_e$ times
$N_j-M_j$. For any block the sum is exactly $A_e(X)-A_e(M)$, and
over all changes it is $A_e(N)-A_e(M)$. Thus each block pays its own
changes and the total covers $I_e-R_e+H_e$. This is
[Offer.additive](TriangleFree/MarkCreditOffer.lean), with the linear
part of the book value included there as well.

## Which turns to prescribe

Use the following [reference properties](TriangleFree/MarkCreditReference.lean).
An [old chord](TriangleFree/ReferenceChord.lean) has exactly one partner
in $M$. A [tree edge in $M$](TriangleFree/ReferenceTight.lean) has at most
one old chord and $R_e=0$. At a missing tree edge with an old
chord, $R_e=Q_e-q(M)$, where $q$ is the sum of charges of complete
leaves. If a missing tree edge belongs to several prescribed pages
and its book has an old chord or leaf spoke, the two complete old tips
form a [four-cycle](TriangleFree/DarkSquare.lean) with that edge as
a diagonal. A book with no old chord or old leaf spoke is called *dry*.

Consider a centered page on partners $e=uv$, $f=ui$ and chord $g=vi$.
Mark $e$ on this page if its book has two distinct leaf spokes at $u$
in the union. They need not be on visible pages. If the page is visible,
the two spokes and the partners exhaust all four available incidences
at $u$. In particular both partners are exclusive, only one can be
marked, and neither can be on another visible centered page. Any
further visible page through either partner must use one of the two
private spokes and hence be a leaf of the marked book.
See [mark_center](TriangleFree/MarkCenter.lean).

Assign each visible chord in $N$ to a partner absent in $N$. At least
one is absent by triangle avoidance. If both are absent, choose an
unmarked one. A red tree edge needs the chords assigned to it, and
a blue tree edge needs its old chords. The latter are all visible
because their other partners are old. Call the book *busy* if it
needs at least one chord.

Make the following [turns](TriangleFree/RuleBase.lean), breaking ties
by fixed orders.

* At a busy book, if any needed chord changes, pair the tree edge with
  one such chord where they meet. The two have opposite colors. A blue
  chord can be chosen only by its assigned partner. A red chord can be paired
  only with its unique partner absent in $M$.
* If the book is marked on a page it needs, pair the partners at $u$.
  Indeed, for a blue tree edge the other partner is old. For a red
  tree edge the other partner must be blue by the assignment rule.
  The mark forces exclusivity, so the colors are opposite. This turn
  uses the center, while the chord turn uses an outer vertex. The other
  partner has no visible leaf on which a turn could compete at $u$.
* At every book that is not busy, protect each visible leaf by pairing
  two opposite colors on that page. Pair the spokes at their tip if
  possible. Otherwise the tree edge is exclusive and at least one
  spoke has the opposite color, by avoidance. Use that spoke at its
  hub. There are at most two visible pages through the edge. When two leaves use the
  tree edge, choose different hubs. They cannot both force the same
  hub, since then their spokes at the other hub would both be common,
  leaving no room there for the tree edge.
* At a retained visible triangle pair any two opposite colors.
  Both exist by avoidance. The triangle's edges are private.

These prescriptions are disjoint at each vertex. A marked book needs
no leaf turn when the center is reserved, and all leaf spokes are
private. Complete and orient the turns as in [the reading procedure](QueryBudget.md).

## One rule for transferring a charge

Now let $e$ be absent from both matchings. This makes its pages
invisible. A common chord keeps its old assignment. Assign each
new chord to a partner absent from both matchings, preferring a dry
one when there is a choice. To see why this is possible, suppose the book on $e$
has old activity. It cannot have only this page, since the chord is
new. The old four-cycle at $e$ implies $f\notin M$, since otherwise
the mate $g$ of $f$ on the cycle would also be old. The book on $f$
must be dry. A second old four-cycle meeting the first at $u$ would
coincide with it by the degree bound, yet the vertex opposite $u$
would be both $v$ and $i$. See [other_dry](TriangleFree/DarkTwin.lean).

At a dry book with missing base, leave the ends at hubs and centered
tips unpaired, retaining the leaf-tip rule. Every priced incidence
then comes from $N$ since the book has no old chords or spokes. Here and below removing
an internal join exposes opposite signs at the same terminal, so the
terminal sums do not change. At a book with old activity retain the
internal hub turns. At a [centered tip](TriangleFree/RuleWetJoin.lean)
join $f,g$ if both change and
their signs at $i$ are opposite. For the estimate we need this only
when both are removed or both are inserted.

For a book with old activity [send](TriangleFree/DarkSender.lean)
$D_K$ from $e$ to $f$ under the following conditions. The last column
names the indicator used for the transfer.

| Chord | Condition | $d_K(X)$ |
| --- | --- | --- |
| Old | $f$ is red, $e$ is marked on the page, and either $g$ is common or the signs of $f,g$ at $i$ agree | $1-X_f$ |
| New | $f$ is blue and the signs of $f,g$ at $i$ agree | $X_g$ |

The indicator is zero at $M$ and one at $N$. It records the change
of a single edge. The sender needs the deduction only if that edge
changes. At the receiver, changing that edge guarantees a chord
with the base absent. We check both implications.

**Sender.** Let $U_e$ consist of pages whose old chord belongs to this
book or whose chord is assigned to it in $N$. Count each page once. Set

$$
 A_e(X)=\sum_{K\in U_e}D_K X_{g(K)}
           -\sum_{K\text{ sent by }e}D_K d_K(X).
$$

At $M$ the sum is the old charge because every old chord on a missing
edge was assigned there. At $N$ the sum includes all assigned charges,
and each outgoing charge is subtracted once. Without an overload,
[all selected chords fit](TriangleFree/DarkPrice.lean). For an even
number $C$ of chords, group them in pairs. For odd $C$ there is at most
one complete leaf, and we can include it at a total cost of at most
$Q_e(C+1)/2$.

Now suppose there is an overload and $X_g=1$ for a page in $U_e$.
The two leaf spokes must be at $u$, since $g$ uses one unit at $v$.
This remains true in a dry book since $g$ and all selected leaf spokes
then belong to $N$. But in a [dry book](TriangleFree/SpanDry.lean)
the two spokes and the end of $g$ attributed to $u$ would give three
exposed ends at a single terminal. So the book has old activity. Its
internal hub turns enforce the degree bound including the auxiliary
partner $f$, giving $X_f=0$. Moreover $e$ is marked.

If $g$ is old, $f$ was old and was removed. When $g$ is common this
already gives the transfer. If $g$ is new, $f$ is blue by the assignment rule and
the four-cycle argument. For two changes, opposite signs
would have joined them, contradicting $X_g=1$ and $X_f=0$. Hence the
charge was sent and $d_K(X)=1$. This cancels each possible loss,
giving the [sender bound](TriangleFree/DarkOffer.lean).

**Receiver.** At a red receiver $f$ keep the internal joins at $i$,
leaving the ends at $u$ and at centered tips exposed. At $u$ the two
private spokes of the sending book lie outside the receiving book.
They use two of the four available incidences, leaving at most two in
the receiving book. Hence the degree bound survives. At a dry
blue book leave all hub and centered-tip ends exposed. Its priced
edges are all insertions and respect both degrees. In both cases
retain the leaf-tip rule.

For each incoming charge,

$$
 d_K(X)=1\quad\Longrightarrow\quad X_f=0,\quad X_g=1.
$$

For a common chord this is immediate. Otherwise the two changes have
equal signs at $i$. At a [blue receiver](TriangleFree/JointBlue.lean)
these ends are exposed at $i$. At a [red receiver](TriangleFree/JointRed.lean)
the other ends have the reversed signs and are both exposed at the
terminal of $u$. A block cannot use two starts or two ends there.
Thus it cannot perform both changes. This proves the implication in
both colors, independently of the sender's choice of blocks.

## One bound for every live book

Let $e$ now denote any tree edge present in at least one matching.
Write $h=X_e$ and $C$ for the number of selected chords, including
invisible ones. The formula for $G_e$ gives the following rule.
Choose affine functions $W(X)$ and $L(X)$ with $0\le W(X)\le Q_e$
and $L(X)\ge0$ on tested hybrids. Suppose that

* $W(X)>0$ forces $h=0$, $C\ge1$ and no overload,
* $L(X)$ covers the charge $q(X)$ of the complete leaves whenever
  $h=1$ or $W(X)>0$.

Then $A_e=W-L$ works on all tested hybrids. Indeed, if $W>0$ the
formula gives $G_e\ge Q_e-q$. If $W=0$, we have $G_e\ge-q$ when
$h=1$, and $G_e\ge0$ otherwise. In the latter case an odd chord count
without overload permits at most one complete leaf. This proves the
bound directly on the full book.

**Ordinary busy book or red receiver.** Put
$W=Q_e(1-X_e)$. For an ordinary busy book, whenever $X_e=0$, some
needed chord is present. It is common or joined to the tree edge.
That chord uses one unit at its outer hub. At the other hub either
there is at most one leaf spoke or the center turn keeps the other
partner present. This [excludes overload](TriangleFree/BrightBound.lean).
At a red receiver, the incoming charge ensures a retained chord by
the implication above. Its other hub has at most one available leaf
spoke, by privacy of the two spokes at the sender.

All charges assigned to a live edge are visible, by the assignment of
invisible chords above. Every leaf complete in a hybrid is visible too,
since the tree edge is live. For each visible leaf $K$, choose a spoke $s_K$ absent on the
side containing the tree edge and put

$$
 L(X)=\sum_{K\text{ visible leaf}}D_K X_{s_K}.
$$

Such a spoke exists by avoidance. This one expression covers all
leaf deductions, including on blocks which did not change $e$.

* For a red tree edge $A_e(M)=0$. At $N$ the assigned charges and the
  visible leaf charges together fit in one budget, since there are at
  most two visible pages. At a red receiver add the one incoming
  charge. Its page is invisible, and at most one visible page can
  occur, since the two private spokes leave room at the shared hub
  for just one further edge besides the receiving edge. There is only
  one incoming charge because a present tree edge has at most one old
  chord. This gives $A_e(N)\ge I_e+H_e$ in either case.
* For a blue tree edge with an old chord, every visible leaf was
  complete in $M$. Indeed, a shared edge already has two complete
  old tips, both visible, and a private edge has only the chord page.
  Hence $A_e(M)=Q_e-q(M)=R_e$ and $A_e(N)=0=I_e+H_e$.

**Dry blue book.** Put $L=0$ and $W=\sum_{K\text{ received}}D_K X_{g(K)}$.
There are at most two incoming chords, since the new tree edge leaves
one unit per hub in $N$. No leaf can be complete and no hub can have
two leaf spokes because all such spokes come from $N$. The receiver
implication gives the required condition on $W$. At $M$ this function
vanishes, and at $N$ it pays all incoming charges.

**Remaining books.** Put $W=L=0$. The old and assigned charges and
all transfers vanish. The protected leaf turns prevent a complete
leaf whenever the tree edge is selected.

This proves both endpoint conditions and the block bound. The formal
proof uses [one estimate for both colors](TriangleFree/MarkCreditPivots.lean),
[ordinary turns](TriangleFree/BrightOffer.lean) and
[the two receiver cases](TriangleFree/BrightTest.lean). Agreement
of the two readers on the transfer itself is proved in
[transfer_joint](TriangleFree/DarkJoint.lean). Each transfer has equal
and opposite endpoint contributions, even if its distinguished edge
belongs to different trails in the two books.
