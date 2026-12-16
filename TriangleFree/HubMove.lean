-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubTheorem

@[expose] public section

/-! Moving one endpoint across the central edge changes the budget
length by exactly its own length, with the sign depending on the side
of the other terminal. This also covers coinciding terminals. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b j : Fin n} {U V S T : Finset (Fin n)}
    {d : Fin m} {own : Fin m → Fin n} {W B L W' B' L' : ℚ}

theorem HubPlan.central_price (R : P.HubPlan S T a b d own) (_l : P.Laws) (_ev : P.EvenExchange) :
    P.assigned T own a - P.rho a b =
      P.budget a b d / 2 + (P.assigned T own a - P.assigned T own b) / 2 := by
  have zero : P.budget a b d = P.q d := by simp [budget,R.edge.incidence]
  rw [zero,R.rate a R.first,R.rate b R.second,ite_eq_left rfl,ite_eq_right R.edge.ne,
    P.rho_eq R.edge.symm (P.strong_eligible R.strong),P.q_eq R.edge.symm,rebate]
  ring

theorem HubPlan.from_second (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (r : P.Route b j U W B L) (su : U ⊆ T) :
    (∑ e ∈ P.treeEdges U, P.budget a b e) =
      P.assigned T own b + P.assigned T own j - 2 * P.rho b j := by
  have ha := R.sub R.first
  have hb := R.sub R.second
  by_cases bj : b = j
  · subst j
    rw [(r.single rfl).1,P.treeEdges_singleton,sum_empty,P.rho_self,R.rate b R.second,
      ite_eq_right R.edge.ne]
    ring
  have sum : (∑ e ∈ P.treeEdges U, P.budget a b e) =
      ∑ e ∈ P.treeEdges U, P.adjustedLength (P.assigned T own) e := by
    refine sum_congr rfl fun e he => (R.owner.length l ev R.ab ha hb ?_).symm
    obtain ⟨g,hi,hj⟩ := mem_treeEdges.mp he
    exact mem_treeEdges.mpr ⟨g,su hi,su hj⟩
  have cost := R.owner.cost l ev R.ab ha hb (r.isTree l) su
    (one_lt_card.mpr ⟨b,r.first,j,r.last,bj⟩)
  simp only [r.first,not_true_eq_false,and_false,ite_false,add_zero] at cost
  rw [sum]
  linarith only [cost,(r.exact_loss l).2.1,r.adjusted_distance l (P.assigned T own)]

theorem HubPlan.move_length (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (r : P.Route b j U W B L) (s : P.Route a j V W' B' L') (su : U ⊆ T) (sv : V ⊆ T) :
    (∑ e ∈ P.treeEdges U, P.budget a b e) =
        P.budget a b d + (∑ e ∈ P.treeEdges V, P.budget a b e) ∨
    (∑ e ∈ P.treeEdges V, P.budget a b e) =
        P.budget a b d + (∑ e ∈ P.treeEdges U, P.budget a b e) := by
  have good := P.strong_eligible R.strong
  by_cases bv : b ∈ V
  · right
    cases s with
    | point => exact (R.edge.ne (mem_singleton.mp bv)).elim
    | @step a p j V W' B' L' e h g out tail =>
      have tip := tail.head_tip l h g out
      have bp := tip.only b bv R.ab
      subst p
      have de := h.unique R.edge.symm
      subst e
      rw [tip.treeEdges_eq,sum_insert tip.edge_out,erase_insert out,R.from_second l ev r su,
        R.from_second l ev tail (insert_subset_iff.mp sv).2]
  · left
    have step := Route.step R.edge good bv s
    have tip := s.head_tip l R.edge good bv
    rw [R.from_second l ev r su,← R.from_second l ev step (insert_subset_iff.mpr ⟨su r.first,sv⟩),
      tip.treeEdges_eq,sum_insert tip.edge_out,erase_insert bv]

theorem HubPlan.move (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (r : P.Route b j U W B L) (s : P.Route a j V W' B' L') (su : U ⊆ T) (sv : V ⊆ T) :
    P.allowance T own a b a j V ≤
      P.allowance T own a b b j U + (P.assigned T own a - P.rho a b) := by
  have pos : 0 < P.budget a b d := by simpa [budget,R.edge.incidence] using R.strong.1
  unfold allowance
  rw [R.central_price l ev]
  rcases R.move_length l ev r s su sv with eq|eq <;> linarith only [eq,pos]

theorem HubPlan.move_right (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (r : P.Route j b U W B L) (s : P.Route j a V W' B' L') (su : U ⊆ T) (sv : V ⊆ T) :
    P.allowance T own a b j a V ≤
      P.allowance T own a b j b U + (P.assigned T own a - P.rho a b) := by
  simpa only [allowance,add_comm (P.assigned T own j)] using
    R.move l ev (r.reverse l) (s.reverse l) su sv

end TriangleFree.Forest.Model
