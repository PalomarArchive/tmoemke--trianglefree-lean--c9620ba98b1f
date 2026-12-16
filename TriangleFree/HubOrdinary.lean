-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubPlan
public import TriangleFree.HubSpokes

@[expose] public section

/-! The ordinary spoke comparison uses the assigned price at the
opposite endpoint. Only the distinguished edge in the forward
orientation can need the additional rebate. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {S T : Finset (Fin n)} {a b x u v : Fin n} {d e f g : Fin m}
    {own : Fin m → Fin n} {K : G.Page}

theorem HubPlan.ordinary (R : P.HubPlan S T a b d own) (l : P.Laws)
    (H : Frame K x u v e f g) (hk : K ∈ P.T) (he : e ∈ P.treeEdges S)
    (ng : ¬ P.Eligible g) (nf : ¬ P.Eligible f) :
    P.w g - P.w f ≤ P.w e - P.assigned T own v +
      (if u = a ∧ v = b then P.rebate a b else 0) := by
  have strong := (R.core.all e he).strong l
  have good := P.strong_eligible strong
  have hv := ((link_treeEdges H.E good).mp he).2
  have gap := (H.leaf_weights l hk strong ng nf).1
  have allow : P.rebate u v ≤ (if v = a then P.rebate a b else 0) +
      (if u = a ∧ v = b then P.rebate a b else 0) := by
    by_cases central : G.Links e a b
    · rcases H.E.cases_ends central with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [H.E.ne.symm]
      · simp [H.E.ne.symm,P.rebate_symm u v]
    · have zero := R.zero e he central
      rw [P.link_rebate H.E] at zero
      have pos := P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
      rw [zero]
      split <;> split <;> linarith only [pos]
  rw [R.rate v hv]
  rw [rebate] at allow
  linarith only [allow,gap,P.rho_eq H.E good]

end TriangleFree.Forest.Model
