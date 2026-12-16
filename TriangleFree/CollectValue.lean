-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectLeaf
public import TriangleFree.CollectEdges

@[expose] public section

/-! The linear weights in one book. A selected spoke pays its own hub
quote and the possible bonus. The saturation and triangle deductions
are separate from this linear part. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {K : G.Page} {X : Word m}
    {H : Graph n k} {edge : Fin k → Fin m} {page : H.Page → G.Page}

noncomputable def pieceWeight (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) : Vec m := fun t =>
  if t = e then P.budget a b e / 2
  else if h : ∃ q : Fin n × Fin n × G.Page, G.Links e q.1 q.2.1 ∧
      P.LeafOn T e q.2.2 ∧ spokeId e q.1 q.2.2 = t then
    P.quoteAt T own e h.choose.1 h.choose.2.2 +
      P.extraAt T own a b e h.choose.1 h.choose.2.1 h.choose.2.2
  else 0

theorem HubPlan.spoke_weight (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (link : G.Links e u v) (hk : K ∈ P.fan T X e u) :
    P.pieceWeight T own a b e (spokeId e u K) =
      P.quoteAt T own e u K + P.extraAt T own a b e u v K := by
  have ne : spokeId e u K ≠ e :=
    fun eq => (P.spoke_removed he hk).2.2 (eq.symm ▸ he)
  have ex : ∃ q : Fin n × Fin n × G.Page, G.Links e q.1 q.2.1 ∧
      P.LeafOn T e q.2.2 ∧ spokeId e q.1 q.2.2 = spokeId e u K :=
    ⟨(u,v,K),link,((fan_from link).mp hk).1,rfl⟩
  rw [pieceWeight,ite_eq_right ne,dite_eq_left ex]
  obtain ⟨h,leaf,eq⟩ := ex.choose_spec
  have fan : ex.choose.2.2 ∈ P.fan T X e ex.choose.1 := by
    exact (fan_from h).mpr ⟨leaf,by rw [eq]; exact ((fan_from link).mp hk).2⟩
  obtain ⟨_,i,j⟩ := R.spoke_inj l ev he he fan hk eq
  have r : ex.choose.2.1 = v := by
    rw [i] at h
    exact h.right_eq link
  rw [i,j,r]

omit [Fintype β] in
theorem ledger_value (C : G.Cut (P.ledger T e)ᶜ H edge page) (X : Word m) (w : Vec m) :
    value (w ∘ edge) (X ∘ edge) = ∑ t ∈ (P.ledger T e).filter (fun t => X t = true), w t := by
  have eq : value (w ∘ edge) (X ∘ edge) = ∑ t ∈ P.ledger T e, w t * bit (X t) := by
    unfold value
    refine sum_bij (fun i _ => edge i) (fun i _ => ?_)
      (fun _ _ _ _ h => C.inj h) ?_ (fun _ _ => rfl)
    · simpa using C.outside i
    · intro t ht
      obtain ⟨i,hi⟩ := C.onto t (by simpa using ht)
      exact ⟨i,mem_univ _,hi⟩
  rw [eq,sum_filter]
  exact sum_congr rfl fun t _ => by cases X t <;> simp [bit]

theorem HubPlan.piece_value (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (C : G.Cut (P.ledger T e)ᶜ H edge page) (X : Word m) :
    value (P.pieceWeight T own a b e ∘ edge) (X ∘ edge) = bit (X e) * (P.budget a b e / 2) +
      ((∑ K ∈ P.fan T X e (G.edge e).1, (P.quoteAt T own e (G.edge e).1 K +
        P.extraAt T own a b e (G.edge e).1 (G.edge e).2 K)) +
       (∑ K ∈ P.fan T X e (G.edge e).2, (P.quoteAt T own e (G.edge e).2 K +
        P.extraAt T own a b e (G.edge e).2 (G.edge e).1 K))) := by
  rw [ledger_value C,R.ledger_sum l ev he X]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · cases X e <;> simp [pieceWeight,bit]
  · exact sum_congr rfl fun _ hk => R.spoke_weight l ev he (G.links_edge e) hk
  · exact sum_congr rfl fun _ hk => R.spoke_weight l ev he (G.links_edge e).symm hk

end TriangleFree.Forest.Model
