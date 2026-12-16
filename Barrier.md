# Why a book cannot always absorb an overload

**Failed claim.** The numerical pair and spoke bounds suffice to choose a valuation on a book whose score is between the ordinary capacitated score and the unrestricted score, and which pays the entire charge of a single assigned chord even at every overload. Here “unrestricted” means dropping only the two degree bounds at the hubs, retaining the tip loads, parity and full-page deductions. These two score bounds would preserve the previously proved ordinary forward comparison and the upper argument using the unshifted list. The extra payment would avoid coordinating a charge with the other book.

**Witness.** Take tree-edge budget $Q=6$, two leaf tips $x,y$ with $A=0$, $B=2$, no bonus, leaf charges $D_x=D_y=2$, and a centered page with charge $D_g=3$. The spoke differences are strictly below $Q/2$, and all pairwise charge sums are strictly below $Q$. Write $V(ij:rs)$ for the value with hub bits $i,j$ and loads $r,s$ at $x,y$. When a load is one, choose the particular slot specified by the exchange. No symmetry of $V$ is needed.

At $01:12$ the intended overload uses both spokes at the second hub, the mate of the $y$-spoke at the first hub, no tree edge in the original selection, and one routed chord using the first hub as an endpoint. Its tip loads and desired parities follow by adding one to both hub counts. With original spoke price $F=4$ the proposed extra payment requires

$$ V(01:12)\ge F + D_g-Q/2 = 4.$$

The ordinary capacitated score gives $V(10:01)\ge5$ by taking the second spoke and the tree bit, and $V(00:22)\ge4$ by taking all four spokes and no tree bit.

The unrestricted scores are upper bounds for every labeling. They follow by choosing one of the two orientations at each load-one tip. If $a,b$ count the spokes at the hubs, $d$ counts complete tips and $p$ is the tree bit, the value is $2b+p(3-2d)$ with hub bits $(a+p,b+p)$ modulo two.

| State | Upper bound |
| --- | ---: |
| $00:02$ | 3 |
| $00:11$ | 5 |
| $11:02$ | 2 |
| $01:01$ | 3 |
| $10:12$, $10:21$ | 4 |
| $01:12$, $01:21$ | 5 |
| $11:22$ | 3 |

**Contradiction.** Compare $01:12$ to $10:01$. The differing positions are the two hub bits, one $x$ slot and one $y$ slot. Prescribe the first hub bit in the exchange axiom. Writing $z$ for the value on the resulting $11:11$ word when the $y$ slot is exchanged, we need

$$9\le\max\{4+3,\ 2+5,\ z+3\}.$$

In particular this $11:11$ word is feasible and $z\ge6$. Compare it to $00:22$ and prescribe the first hub bit again. The same three choices now imply

$$z+4\le\max\{5+3,\ 5+4,\ 4+5\}=9,$$

a contradiction. The argument allows additional words to be forbidden if they are unnecessary for the lower bounds.

**Scope.** This rules out the stated universal local interpolation, including the unrestricted score itself, under the displayed numerical inequalities alone. It does not assert that these prices occur at a critical objective. It leaves open gate designs changing the boundary information or the upper argument, and leaves intact the comparison that assigns away from overloads or transfers a charge between books. The proof uses exact integers and is outside Lean.
