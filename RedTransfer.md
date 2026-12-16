# Transferring an old chord without priority pairing

This modification of the old-chord transfer in Release 58 removes the priority pairing in the sending book and the test for an unpaired end in the receiving book. It uses the same reference facts, degree bounds, privacy and local comparison estimate as the original transfer. It is a mathematical proof. It has not been formalized in Lean.

Let $e=uv$ be missing in both colors with an old square on its hubs. Let $g=vi$ be an old chord of the book on $e$, and $f=ui$ its other partner. By the reference property $f$ is old as well. If $f$ and $g$ both disappear and have opposite signs at $i$, join them there in the book on $e$. Otherwise do not impose a join at this tip. At the hubs keep the ordinary internal turns. No priority rule on the leaf spokes is needed.

Transfer $D'_g$ from $e$ to $f$ if both of the following hold.

1. The edge $f$ is in $M\setminus N$ and the union contains two distinct leaf spokes of the book on $e$ at $u$.
2. Either $g$ is common or it is in $M\setminus N$ and the signs of $f,g$ at $i$ agree.

Make the decision before any laminar grouping, whether or not an overload eventually occurs. Each transfer subtracts $D'_g$ from the required credit at $e$ and adds the same amount at $f$.

## The sending book

An overload with $g$ present can only occur at $u$, since $g$ itself occupies a unit at $v$. Both leaf spokes at $u$ must then be present and $f$ must be absent. The block is therefore the unique one removing $f$. If $g$ also disappears globally, opposite signs at $i$ would have joined the two changes, preventing $g$ from being present in that block. Thus the loss of $D'_g$ can occur at most once and only when its transfer has been made. This argument imposes no condition on how the opposite-color turns were chosen at $u$ or $v$.

## The receiving book

For a transfer to $f=ui$, leave the end of $f$ at $u$ unpaired in the auxiliary graph of the book on $f$. If it was paired, delete just this join, leaving its former mate unpaired there as well. Do this only in the receiving book. Keep all physical turns and all turns in the other books. The two newly exposed ends contribute opposite signs at the same terminal, so terminal sums and terminal parities do not change. No ordinary slot or leaf-tip assignment changes.

This deletion preserves the degree bound at $u$ for every subcollection of the resulting trails. Indeed $f$ and the two distinct leaf spokes of the book on $e$ already account for at least three incidences at $u$ in the union, with multiplicity. By privacy neither of these two spokes can occur in the auxiliary graph of $f$. Thus the entire union of the two colors in this auxiliary graph contains at most two incidences at $u$. At the other hub the old internal turns still enforce its degree bound. The book on $f$ can receive at most one old transfer because the present tree edge $f$ has at most one old chord. The transfer to an empty blue book is a different case and cannot apply here.

The block removing $f$ retains $g$. If $g$ is common this is immediate. Otherwise the end of $g$ at $v$ is unpaired in the book on $f$, since its other partner $e$ is absent. This end is sent to the same terminal $u$ as the end of $f$ just exposed. The signs there agree because both are the reversals of the equal signs at $i$. Simplicity of the directed-cycle grouping excludes two ends of the same sign at one terminal in a block. Thus the two changes are separated.

In the block removing $f$, the presence of $g$ prevents an overload at $i$. At $u$ there is room for at most one leaf spoke of the book on $f$ across both colors. This block has $h_f=0$ and $C_f\ge1$, so before deductions its credit is at least $Q_f$. All other blocks give nonnegative credit before deductions. There is at most one visible prescribed page on $f$, since each such page would require another distinct incidence at $u$ besides $f$ and the two private spokes. The page of $g$ is invisible because $e$ is absent.

If there is a visible centered page on $f$, its charge and $D'_g$ sum to at most $Q_f$. No invisible new chord is assigned to $f$, since $f$ is present in $M$ and the assignment of an invisible new chord uses a partner absent in both colors. A common invisible chord retains its original assignment, which was to a missing edge of $M$. If there is a visible leaf instead, one of its spokes must be new because $f\in M$. The leaf can therefore be complete in at most one block. Its possible deduction and $D'_g$ again sum to at most $Q_f$. A leaf complete in any block is visible because $f$ occurs in the union. With no visible page, the single charge bound suffices.

This proves the full credit inequality at $f$, including the transfer and all its visible assignments. For this receiving book use this direct argument in place of the visible-turn estimate. Hence deleting a join in its auxiliary graph does not require the resulting partition to preserve that join. The earlier choice of visible turns and assignments is still used at all other books, unchanged.
