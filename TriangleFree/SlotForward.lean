-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SlotProject
public import TriangleFree.CollectBooks
public import TriangleFree.ForwardTheorem

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X : Word m}

/-- A single selection works for every ordering of each tip's two slots.
The parity test at a hub uses the same selection as the load test at
each of the leaves, including a tip shared by several books. -/
theorem HubPlan.select_all_labels (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X) :
    ∃ Y : Selection G, P.Legal T Y ∧
      (∀ i, P.bookLoad T Y i = P.occupied T X i) ∧
      (∑ e ∈ P.removed T, P.w e * bit (X e)) ≤ P.bookScore T own a b Y ∧
      ∀ e ∈ P.treeEdges T, (∃ A, P.Labels T e X A) ∧
        ∀ B, P.Labels T e X B → P.Boundary T e (projectAt G e) (Y.picks e)
          (ParitySites.project (projectAt G e) B) := by
  obtain ⟨p,U,V,fit,le⟩ := R.forward_books l ev cap avoid
  let Y : Selection G :=
    ⟨fun i => ⟨P.occupied T X i,Nat.lt_succ_of_le (P.occupied_cap T X cap i)⟩,p,U,V⟩
  have valid (e) (he : e ∈ P.treeEdges T) : ValidBook (X e) (P.routed T X e).card
      (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2) (p e) (U e) (V e) := fit e he
  have legal : P.Legal T Y := by
    refine ⟨?_,fun e he => (valid e he).left,fun e he => (valid e he).right,
      fun i hi => R.hub_even l ev X i p U V valid hi⟩
    intro e he K hk
    change K ∈ U e ∪ V e at hk
    rw [(valid e he).union] at hk
    exact fan_frame (G.links_edge e) hk
  refine ⟨Y,legal,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ T
    · rw [bookLoad,ite_eq_left hi]
    rw [bookLoad,ite_eq_right hi]
    exact (R.tip_eq l ev X i p U V valid hi).symm
  · rw [← R.removed_price l ev X] at le
    exact sub_le_iff_le_add'.mp le
  intro e he
  have ok := ((P.legal_picks T Y).mp legal).1 e he
  obtain ⟨A,count⟩ := Tag.two_positions _ (R.pick_cap l ev he (Y.picks e) ok)
  have cond := (R.pick_fits_iff l ev he X (Y.picks e) ok).mp (fit e he)
  rw [count] at cond
  exact ⟨⟨A,cond⟩,fun B labels => (R.boundary_iff l ev he labels (Y.picks e)).mpr (fit e he)⟩

theorem HubPlan.select_labels (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X) :
    ∃ (Y : Selection G) (A : Fin m → Word (n+n)), P.Legal T Y ∧
      (∀ i, P.bookLoad T Y i = P.occupied T X i) ∧
      (∑ e ∈ P.removed T, P.w e * bit (X e)) ≤ P.bookScore T own a b Y ∧
      ∀ e ∈ P.treeEdges T, P.Labels T e X (A e) ∧
        P.Boundary T e (projectAt G e) (Y.picks e) (ParitySites.project (projectAt G e) (A e)) := by
  obtain ⟨Y,legal,load,score,works⟩ := R.select_all_labels l ev cap avoid
  choose! A labels using fun e (he : e ∈ P.treeEdges T) => (works e he).1
  exact ⟨Y,A,legal,load,score,fun e he => ⟨labels e he,(works e he).2 _ (labels e he)⟩⟩

end TriangleFree.Forest.Model
