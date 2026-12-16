-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubPlan
public import TriangleFree.HubSpokes

@[expose] public section

/-! If an eligible partner has been trimmed, the page alone exceeds
its adjusted budget. This locates the central endpoint and gives
both inequalities on the prices of the resulting leaf spokes. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b x u v : Fin n} {d e f g : Fin m} {K : G.Page}
    {S T : Finset (Fin n)} {own : Fin m → Fin n}

theorem HubPlan.trim_gap (R : P.HubPlan S T a b d own) (H : Frame K x u v e f g)
    (hk : K ∈ P.T) (he : e ∈ P.treeEdges S) (out : x ∉ T) (fx : P.Eligible f) :
    P.budget a b f < P.pagePrice a b K := by
  have hv : v ∈ S := by
    obtain ⟨_,hi,hj⟩ := mem_treeEdges.mp he
    rcases H.E with h|h
    · simpa [h] using hj
    · simpa [h] using hi
  have priv : ¬ P.Shared f := fun sh => out (R.sub (R.core.closed _ _ _ H.F.symm sh hv))
  by_contra! fit
  have kept : P.Kept S a b f := by
    refine ⟨fx,⟨e,he,K,hk,H.swap.mem,H.mem⟩,fun L hl fl => ?_⟩
    by_cases ne : K = L
    · exact ne ▸ fit
    · exact (priv ⟨K,hk,L,hl,ne,H.swap.mem,fl⟩).elim
  apply out
  rw [R.trimmed]
  exact (P.hubs_mem S a b x).mpr (.inr ⟨v,hv,f,H.F,kept⟩)

theorem HubPlan.trimmed_side (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : Frame K x u v e f g) (hk : K ∈ P.T) (he : e ∈ P.treeEdges S)
    (out : x ∉ T) (fx : P.Eligible f) :
    u = a ∧ v ≠ b ∧ P.w g - P.w f ≤ P.w e - P.assigned T own v ∧
      P.w f - P.w g ≤ P.w e - P.assigned T own u := by
  have gap := R.trim_gap H hk he out fx
  have low := fx.2 K hk H.swap.mem
  have nn := P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
  have bd : P.q f ≤ P.budget a b f := by
    unfold budget
    split <;> linarith only [nn]
  unfold pagePrice at gap
  have raised : Touch G K a ∧ ¬Touch G K b := by
    by_contra no
    rw [ite_eq_right no] at gap
    linarith only [gap,low,bd]
  rw [ite_eq_left raised] at gap
  have pos : 0 < P.rebate a b := by linarith only [gap,low,bd]
  have bv : b ≠ v := fun eq => raised.2 (H.touch.mpr (.inr (.inr eq)))
  have off : G.incidence a f ≠ 1 := by
    intro af
    have bf : G.incidence b f ≠ 1 := fun h => raised.2 ⟨f,H.swap.mem,h⟩
    have both : G.incidence a f = 1 ∧ G.incidence b f ≠ 1 := ⟨af,bf⟩
    rw [budget,ite_eq_left both] at gap
    linarith only [gap,low]
  have au : a = u := by
    rcases H.touch.mp raised.1 with h|h|h
    · exact (off (by simp [H.F.incidence,h])).elim
    · exact h
    · exact (off (by simp [H.F.incidence,h])).elim
  subst u
  have par := l.outward R.edge R.strong pos ⟨e,H.E,(mem_treeEdges.mp he).1⟩ bv
  have hv := R.core.closed _ _ _ H.E (R.core.all _ he) R.first
  obtain ⟨wg,we,wf⟩ := H.trim_weights l ev hk ((R.core.all _ he).strong l) par fx
  refine ⟨rfl,bv.symm,?_,?_⟩
  · rw [R.rate v hv,ite_eq_right H.E.ne.symm]
    linarith only [low,wg,we,wf,l.increase par]
  · rw [R.rate a R.first,ite_eq_left rfl]
    linarith only [bd,gap,wg,we,wf]

end TriangleFree.Forest.Model
