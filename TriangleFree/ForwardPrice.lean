-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardChoice
public import TriangleFree.ForwardLocal

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

noncomputable def quoteAt (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (e : Fin m) (u : Fin n) (K : G.Page) : ℚ :=
  P.w (spokeId e u K) - P.assigned T own u / 2

noncomputable def extraAt (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (u v : Fin n) (K : G.Page) : ℚ :=
  if v = a ∧ u = b then P.bonus T own a b e (spokeId e u K) (spokeId e v K) else 0

theorem extraAt_nonneg (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (u v : Fin n) (K : G.Page) :
    0 ≤ P.extraAt T own a b e u v K := by
  unfold extraAt
  split
  · exact le_max_left _ _
  exact le_rfl

theorem HubPlan.move_price (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (H : Frame K w u v e f g) (hk : K ∈ P.T) (out : w ∉ T) :
    P.quoteAt T own e u K - (P.quoteAt T own e v K + P.extraAt T own a b e v u K) ≤
      P.budget a b e / 2 := by
  simp only [quoteAt,extraAt,H.spoke_id,H.flip.spoke_id]
  by_cases eq : u = a ∧ v = b
  · obtain ⟨rfl,rfl⟩ := eq
    simp only [and_self,↓reduceIte,bonus]
    have bd := le_max_right (0:ℚ)
      ((P.w g - P.assigned T own u / 2) - (P.w f - P.assigned T own v / 2) -
        P.budget u v e / 2)
    linarith only [bd]
  simpa only [eq,↓reduceIte,add_zero] using R.spoke l ev H hk he out

noncomputable def oldSpokes (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (X : Word m) (e : Fin m) : ℚ :=
  (∑ K ∈ P.fan T X e (G.edge e).1, P.quoteAt T own e (G.edge e).1 K) +
  (∑ K ∈ P.fan T X e (G.edge e).2, P.quoteAt T own e (G.edge e).2 K)

noncomputable def bookValue (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (p : Bool) (U V : Finset G.Page) : ℚ :=
  bookPay p U V (P.quoteAt T own e (G.edge e).1) (P.quoteAt T own e (G.edge e).2)
    (P.extraAt T own a b e (G.edge e).1 (G.edge e).2)
    (P.extraAt T own a b e (G.edge e).2 (G.edge e).1)
    (P.pagePrice a b) (P.budget a b e)

def BookFits (P : Model G β) (T : Finset (Fin n)) (X : Word m) (e : Fin m)
    (p : Bool) (U V : Finset G.Page) : Prop :=
  ValidBook (X e) (P.routed T X e).card
    (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2) p U V

end TriangleFree.Forest.Model
