-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubBase

@[expose] public section

/-! Ordinary leaf spokes compare through reservation losses. For a
trimmed page, the former partner fixes the two spoke weights exactly. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {x u v : Fin n} {e f g : Fin m} {K : G.Page}

theorem Laws.rho_gap (l : P.Laws) (u v x : Fin n) :
    P.rho u x - P.rho v x ≤ P.z u - P.rho u v := by
  have cmp := P.rho_min l.exchange l.slack v u x
  rw [P.rho_symm v u] at cmp
  rcases min_choice (P.rho u v) (P.rho u x) with h|h
  · linarith only [cmp,h,P.rho_le l.exchange l.slack u x]
  · linarith only [cmp,h,P.rho_le l.exchange l.slack u v]

theorem Frame.leaf_weights (H : Frame K x u v e f g) (l : P.Laws) (hk : K ∈ P.T)
    (_strong : P.Strong e) (ng : ¬ P.Eligible g) (nf : ¬ P.Eligible f) :
    P.w g - P.w f ≤ P.z u - P.rho u v ∧ P.w f - P.w g ≤ P.z v - P.rho u v := by
  rw [H.weak_price l hk ng,H.flip.weak_price l hk nf,add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]
  exact ⟨l.rho_gap u v x,by rw [P.rho_symm u v]; exact l.rho_gap v u x⟩

theorem Frame.trim_weights (H : Frame K x u v e f g) (l : P.Laws) (ev : P.EvenExchange)
    (hk : K ∈ P.T) (strong : P.Strong e) (par : P.Parent v u) (fx : P.Eligible f) :
    P.w g = P.z u + P.gain K ∧ P.w e = P.z v ∧ P.w f = P.z v + P.q f := by
  have xv : P.Adj x v := ⟨f,H.F,fx⟩
  have px := par.next l xv.symm H.H.ne.symm
  obtain ⟨_,uv,_,we,zero⟩ := l.prices par H.E
  obtain ⟨_,vx,_,wf,_⟩ := l.prices px H.F.symm
  have eq := (par.1.1.tree_pair l).attach_loss l ev (by simp) xv
    (by simp [H.H.ne,H.F.ne])
  rw [fee,P.rebate_symm x v,← wf] at eq
  have base := P.rho_eq H.E (P.strong_eligible strong)
  have gain := H.gain_eq hk l.pages
  unfold loss at base eq
  refine ⟨by linarith only [gain,base,eq,uv],by rw [we,zero strong,sub_zero],?_⟩
  rw [P.q_eq H.F.symm]
  linarith only [vx,P.rho_eq H.F.symm fx]

end TriangleFree.Forest.Model
