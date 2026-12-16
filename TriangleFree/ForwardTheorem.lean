-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardTotal

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

/-- Simultaneous forward representation on a whole component. The
outside prohibitions, loads and scores are unrestricted. -/
theorem HubPlan.represent (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X) :
    ∃ Y : Selection G, P.Legal T Y ∧
      (∀ i, P.bookLoad T Y i = P.occupied T X i) ∧
      (∑ e ∈ P.removed T, P.w e * bit (X e)) ≤ P.bookScore T own a b Y := by
  obtain ⟨p,U,V,fit,le⟩ := R.forward_books l ev cap avoid
  let Y : Selection G :=
    ⟨fun i => ⟨P.occupied T X i,Nat.lt_succ_of_le (P.occupied_cap T X cap i)⟩,p,U,V⟩
  have valid (e) (he : e ∈ P.treeEdges T) : ValidBook (X e) (P.routed T X e).card
      (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2) (p e) (U e) (V e) := fit e he
  refine ⟨Y,⟨?_,fun e he => (valid e he).left,fun e he => (valid e he).right,
    fun i hi => R.hub_even l ev X i p U V valid hi⟩,?_,?_⟩
  · intro e he K hk
    change K ∈ U e ∪ V e at hk
    rw [(valid e he).union] at hk
    exact fan_frame (G.links_edge e) hk
  · intro i
    by_cases hi : i ∈ T
    · rw [bookLoad,ite_eq_left hi]
    rw [bookLoad,ite_eq_right hi]
    exact (R.tip_eq l ev X i p U V valid hi).symm
  · rw [← R.removed_price l ev X] at le
    exact (sub_le_iff_le_add'.mp le)

end TriangleFree.Forest.Model
