-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchConnected

@[expose] public section

/-! A noneligible spoke belongs to one prescribed triangle. Its price
is exactly the reservation loss plus the gain of that triangle. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {x u v : Fin n} {e f g : Fin m} {K : G.Page}

theorem Frame.weak_price (H : Frame K x u v e f g) (l : P.Laws) (hk : K ∈ P.T)
    (ng : ¬ P.Eligible g) : P.w g = P.rho u x + P.gain K := by
  refine le_antisymm ?_ (rho_gain l H.H.symm hk H.turn.mem)
  have unique : ∀ L ∈ P.T, g ∈ L.val → K = L := by
    intro L hl gl
    by_contra ne
    exact ng (P.strong_eligible (P.shared_strong l.exchange l.pages hk hl ne H.turn.mem gl))
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (pair_le u x)
  unfold rho
  cases sel : y.1 g
  · rcases P.charge H.H.symm hy sel with le|⟨L,hl,gl,_,le⟩
    · linarith only [py,le,l.pages K hk]
    · rw [← unique L hl gl] at le
      linarith only [py,le]
  · have small : P.q g < P.gain K := by
      by_contra! h
      exact ng ⟨(l.pages K hk).trans_le h,fun L hl gl => unique L hl gl ▸ h⟩
    obtain ⟨hz,pz⟩ := P.remove H.H.symm hy sel
    have slots : slot u + slot x + (slot u + slot x) = del {u,x} := by
      rw [del_two H.H.ne.symm]
      ac_rfl
    rw [slots] at hz
    rw [P.q_eq H.H.symm,loss] at small
    linarith only [small,py,pz,P.pay_le hz]

theorem Frame.spoke_order (H : Frame K x u v e f g) (l : P.Laws) (hk : K ∈ P.T)
    (ng : ¬ P.Eligible g) (par : P.Parent v u) : P.w g ≤ P.w f := by
  have cmp := P.rho_min l.exchange l.slack v u x
  rw [P.rho_symm v u,(l.prices par H.E).2.1,min_eq_right (P.rho_le l.exchange l.slack u x)] at cmp
  rw [H.weak_price l hk ng]
  exact (add_le_add_left cmp _).trans (rho_gain l H.F.symm hk H.swap.mem)

end TriangleFree.Forest.Model
