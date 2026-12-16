-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookState

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

/-- Remove half the assigned price at each end in the tree. -/
noncomputable def netEdge (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (e : Fin m) : ℚ :=
  P.w e - ∑ i ∈ T, P.assigned T own i / 2 * G.incidence i e

theorem net_link (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (h : G.Links e i j) :
    P.netEdge T own e = P.w e - ((if i ∈ T then P.assigned T own i / 2 else 0) +
      (if j ∈ T then P.assigned T own j / 2 else 0)) := by
  have eq (k : Fin n) : G.incidence k e =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    by_cases ki : k = i
    · simp [ki,h.incidence,h.ne]
    simp [ki,h.incidence]
  simp only [netEdge,eq,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq']

theorem net_both (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (inside : (G.edge e).1 ∈ T ∧ (G.edge e).2 ∈ T) :
    P.netEdge T own e = P.w e - P.half T own e := by
  rw [P.net_link T own (G.links_edge e),ite_eq_left inside.1,ite_eq_left inside.2,half]
  ring

theorem net_fan (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (hu : u ∈ T) (hk : K ∈ P.fan T X e u) :
    P.netEdge T own (spokeId e u K) = P.quoteAt T own e u K := by
  obtain ⟨_,_,out,_,_,_,H,_⟩ := mem_fan.mp hk
  rw [quoteAt,H.spoke_id,P.net_link T own H.H,ite_eq_right out,ite_eq_left hu,zero_add]

theorem net_sum (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n) (X : Word m) :
    (∑ e ∈ (P.removed T).filter (fun e => X e = true), P.netEdge T own e) =
      (∑ e ∈ P.removed T, P.w e * bit (X e)) -
      ∑ i ∈ T, P.assigned T own i / 2 * (P.occupied T X i : ℚ) := by
  simp only [netEdge,sum_sub_distrib,P.occupied_cast,mul_sum,← mul_assoc]
  rw [sum_comm (s := (P.removed T).filter (fun e => X e = true)) (t := T)]
  congr 1
  · rw [sum_filter]
    exact sum_congr rfl fun e _ => by cases X e <;> simp [bit]
  apply sum_congr rfl
  intro i _
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by cases X e <;> simp [bit]

theorem HubPlan.removed_price (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (X : Word m) :
    (∑ e ∈ P.removed T, P.w e * bit (X e)) -
      (∑ i ∈ T, P.assigned T own i / 2 * (P.occupied T X i : ℚ)) =
      (∑ e ∈ P.treeEdges T, (P.w e - P.half T own e) * bit (X e)) +
      (∑ K ∈ P.chords T X, (P.w (P.chordOf T K) - P.half T own (P.chordOf T K))) +
      ∑ e ∈ P.treeEdges T, P.oldSpokes T own X e := by
  rw [← P.net_sum,R.removed_sum l ev X (P.netEdge T own),sum_filter]
  congr 1
  · congr 1
    · refine sum_congr rfl fun e he => ?_
      rw [P.net_both T own (mem_treeEdges.mp he).2]
      cases X e <;> simp [bit]
    exact sum_congr rfl fun K hk => P.net_both T own (P.chordOf_spec l hk).1.hubs
  refine sum_congr rfl fun e he => ?_
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ hk => P.net_fan T own hu hk)
    (sum_congr rfl fun _ hk => P.net_fan T own hv hk)

end TriangleFree.Forest.Model
