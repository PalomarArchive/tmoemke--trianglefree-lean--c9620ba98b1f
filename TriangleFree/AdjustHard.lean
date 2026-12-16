-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustOutside
public import TriangleFree.AdjustCenter
public import TriangleFree.AdjustShared
public import TriangleFree.AdjustSquare

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v x y : Fin n} {U : Finset (Fin n)}
    {d e f g h i j : Fin m} {K L : G.Page}

/-- Both pages gain a rebate. Keeping b reserved pays for one of them
in addition to the original shared-edge bound. -/
theorem first_charge (H : Frame K x a v e g h) (J : Frame L y a v e f i)
    (l : P.Laws) (ev : P.EvenExchange) (hk : K ∈ P.T) (hl : L ∈ P.T) (ne : K ≠ L)
    (ba : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (bv : b ≠ v) (bx : b ≠ x) (by' : b ≠ y) :
    P.gain K + P.gain L + P.rebate a b ≤ P.q e := by
  have good := P.strong_eligible (P.shared_strong l.exchange l.pages hk hl ne H.mem J.mem)
  have c := P.shared_reserved l H J hk hl ne ba.ne bv bx by' _ pos.le
    (first_transfer H l ev hk ba strong pos good bv bx)
    (first_transfer J l ev hl ba strong pos good bv by')
  have eq := l.first_loss ev ⟨d,ba,P.strong_eligible strong⟩ ⟨e,H.E,good⟩ bv
  rw [P.q_eq H.E]
  linarith only [c,eq]

/-- A page on a disjoint edge gains a rebate. Once the first spoke is
eligible the other page cannot have b as its tip. -/
theorem second_charge (H : Frame K a u v e h g) (J : Frame L x u v e f i)
    (l : P.Laws) (ev : P.EvenExchange) (hk : K ∈ P.T) (hl : L ∈ P.T) (ne : K ≠ L)
    (ba : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (bu : b ≠ u) (bv : b ≠ v) (ag : P.Eligible g) :
    P.gain K + P.gain L + P.rebate a b ≤ P.q e := by
  have es := P.shared_strong l.exchange l.pages hk hl ne H.mem J.mem
  have bx := H.no_opposite J l hl es ⟨d,ba.symm,P.strong_eligible strong⟩ ⟨g,H.H,ag⟩ bu bv
  have ax := H.tips_ne J ne
  exact P.square_charge l H J hk hl ba.ne bu bv bx ax _
    (second_transfer H J l ev hk hl ba strong pos ag (P.strong_eligible es) bu bv bx ax)

theorem disjoint_charge (H : Frame K a u v e h g) (J : Frame L x u v e f i)
    (l : P.Laws) (ev : P.EvenExchange) (hk : K ∈ P.T) (hl : L ∈ P.T) (ne : K ≠ L)
    (ba : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (bu : b ≠ u) (bv : b ≠ v) (conn : Relation.EqvGen P.Adj a u) :
    P.gain K + P.gain L + P.rebate a b ≤ P.q e := by
  have es := P.shared_strong l.exchange l.pages hk hl ne H.mem J.mem
  rcases H.centered l hk es conn with ag|ah
  · exact second_charge H J l ev hk hl ne ba strong pos bu bv ag
  · exact second_charge H.flip J.flip l ev hk hl ne ba strong pos bv bu ah

end TriangleFree.Forest.Model
