# Avoiding the singleton assertion at a square

The comparison in Release 58 uses opposite signs for a new blue path across a missing diagonal of an old red square. The following additional transfer makes the comparison work for either relation between these signs. In particular the comparison no longer needs the common-side assertion, the resulting singleton property or any additional clause enforcing them. The old-square property of the **reference optimum** is still used. This is a mathematical proof. It has not been formalized in Lean.

## Changes to the comparison

We use the same terminology, charges, partitions and hub terminal conventions as the comparison section of Release 58. Old means in $M$, blue means in $N\setminus M$. A book is called empty here if the tree edge, every chord of the book and every leaf spoke of the book are absent from $M$. The other partners of its chords are auxiliary edges and do not enter this definition.

For **every empty book whose tree edge is blue**, omit all auxiliary partners and join no ends at the hubs or centered tips. Keep the usual ordinary slot rule at leaf tips. The priced changes of this book are all insertions, so every subcollection respects the degree bound at both hubs. Omitting auxiliary partners and these joins leaves the signed terminal sums unchanged. Indeed an auxiliary partner has both ends assigned to the same hub terminal and its signs there are opposite. Deleting a join at a hub removes a cancellation between two opposite signs at the same terminal. This is a book-local choice. Keep the prescribed turns in all other books, in particular at a neighboring book with a visible page involving this edge.

Now let $e=uv$ be absent from both matchings and suppose its hubs belong to an old square of two complete tips. Consider a new chord $g=vi$ of the book on $e$ whose other partner $f=ui$ belongs to $N$. This chord is assigned to $e$, the only partner absent from $N$.

* If the signs of $f,g$ at $i$ are opposite, join the two there in the book on $e$, exactly as for a new blue path in the original comparison.
* If the signs agree, transfer $D'_g$ from $e$ to $f$. In the book on $e$ there is no need to join the two at $i$.

All other assignment and transfer rules stay unchanged. These decisions are made before choosing the laminar families or their partitions.

## Why the receiving book is empty

The old square saturates $u,v$. If $f$ were old, it would be one of the square edges at $u$, and its mate $g$ would also be old. Hence $f$ is blue and $i$ lies outside the square.

If $f$ is private, its only page is the centered page with chord $g$, so its book is empty. If it is shared and had an old chord or an old leaf spoke, the reference property would give another old square on the missing edge $f$. Since this square meets the first one at $u$, the degree bound on $M$ forces the two four-cycles to coincide. The vertex opposite $u$ on the first square is $v$, whereas the vertex opposite $u$ on the second would be $i$. This is impossible.

## Why the receiver can pay

Write $f=ui$. Both $f$ and $g$ have an unpaired end at the hub terminal $i$ in the book on $f$. They have the same sign there. By simplicity in the directed-cycle grouping, a block cannot use two terminal ends of the same sign at the same terminal. Thus the block inserting $g$ does not insert $f$.

This block has $h_f=0$ and $C_f\ge1$. There is no complete leaf in **any** block, since the book has no old leaf spokes and a complete leaf together with $f$ in $N$ would be a forbidden triangle. There is also no overload. At each hub at most one leaf spoke can be in $N$ besides $f$. Consequently the block inserting $g$ contributes
$$
G_f=Q_f\lceil C_f/2\rceil\ge Q_f .
$$
Every other block contributes a nonnegative amount. In fact when $h_f=1$ the value is $Q_f\lfloor C_f/2\rfloor$.

The total incoming charge is at most $Q_f$. Every transferred chord is a distinct selected edge of $N$ incident to one of the two hubs of $f$, and each hub has room for only one such edge besides $f$. If there are two transfers, the chords lie on distinct pages, so the adjusted pair bound applies. If there is one, the singleton bound applies. One block paying $Q_f$ suffices for all of them. The receiver has $R_f=I_f=0$, since its book is empty at $M$ and $f$ is selected in $N$. It cannot receive a transfer of an old chord, which requires a receiving edge in $M\setminus N$. We have thus proved the comparison inequality at $f$ including all incoming charges. If no transfer arrives, the same argument gives the required nonnegative lower bound. This direct estimate replaces the restricted visible-page estimate at these empty blue books, so discarding the local joins in them is harmless.

## Why the sender is covered

At $e$ each nonoverloaded block can pay for all the old chords it retains and all assigned new chords it inserts. An overload loses the charge of a single chord. For the new chord considered here the block inserting $g$ is unique. If $f,g$ are joined, both are inserted in this block. It cannot overload at $u$, since $f$ uses one of the two units there, or at $v$, since $g$ uses one there. If their signs agree, the outgoing transfer covers the possible loss of exactly this charge, even if the partition happens not to cause an overload. The ordinary hub turns and the [old-chord transfer](RedTransfer.md) are unaffected, since the changed join is at a centered tip and both edges are new.

The receiver has a blue tree edge and the sender has an edge absent in both colors. No new receiver is a sender. The transfer records depend only on the two books and their existing signs. Their contributions therefore cancel in local expectation using the same joint observation budget as the old transfers.
