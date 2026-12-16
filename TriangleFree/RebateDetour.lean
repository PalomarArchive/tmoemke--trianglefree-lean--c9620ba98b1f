-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustRoot

@[expose] public section

/-! When a detour crosses the central edge, the detour term itself
covers the rebate. On the near side a pair through the hub survives,
except when both terminals and the attachment are the hub. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i j p : Fin n} {d : Fin m}

theorem Laws.far_detour (l : P.Laws) (edge : G.Links d a b) (good : P.Eligible d)
    (low : P.rho a b < P.z a) (ip : P.rho a i = P.z a) (jp : P.rho a j = P.z a)
    (ij : P.rho i j = P.z a) (far : P.rho a p = P.rho a b) (high : P.z b ≤ P.z p) :
    P.rebate a b ≤ P.z p + P.rho i j - P.rho i p - P.rho j p := by
  have cap (v : Fin n) (hv : P.rho a v = P.z a) : P.rho v p ≤ P.rho a b := by
    have le := P.rho_min l.exchange l.slack a v p
    rw [hv,far] at le
    exact le_of_not_gt fun h => (lt_min low h).not_ge le
  unfold rebate
  linarith only [cap i ip,cap j jp,ij,high,P.rho_eq edge good,P.q_eq edge,good.1]

theorem Laws.near_detour (l : P.Laws) (ai : P.rho a i = P.z a) (aj : P.rho a j = P.z a)
    (ij : P.rho i j = P.z a) (ap : P.rho a p = P.z a) (higher : p = a ∨ P.z a < P.z p) :
    (i ≠ p ∧ P.rho p i = P.z a) ∨ (j ≠ p ∧ P.rho p j = P.z a) ∨ (i = a ∧ j = a ∧ p = a) := by
  rcases higher with rfl|higher
  · by_cases hi : i = p
    · by_cases hj : j = p
      · exact .inr (.inr ⟨hi,hj,rfl⟩)
      · exact .inr (.inl ⟨hj,aj⟩)
    · exact .inl ⟨hi,ai⟩
  have hit (v : Fin n) (hv : P.rho a v = P.z a) (le : P.rho p v ≤ P.z a) :
      v ≠ p ∧ P.rho p v = P.z a := by
    have lo := P.rho_min l.exchange l.slack p a v
    rw [P.rho_symm p a,ap,hv,min_self] at lo
    refine ⟨?_,le.antisymm lo⟩
    rintro rfl
    rw [P.rho_self] at le
    exact higher.not_ge le
  have cover := P.rho_min l.exchange l.slack i p j
  rw [P.rho_symm i p,ij] at cover
  rcases min_choice (P.rho p i) (P.rho p j) with h|h
  · exact .inl (hit i ai (h ▸ cover))
  · exact .inr (.inl (hit j aj (h ▸ cover)))

end TriangleFree.Forest.Model
