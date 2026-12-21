-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SeparateActive
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer

@[expose] public section

/-! Extract a square subsystem of the tight inequalities and clear
its determinant. The bound depends on the dimension and the largest
coefficient, independently of the number of inequalities. -/
namespace TriangleFree.Strong
open Matrix

variable {ι : Type} [Fintype ι] {m : ℕ}

theorem squareRows (A : ι → Fin m → ℝ)
    (ker : ∀ v, (∀ i, A i ⬝ᵥ v = 0) → v = 0) :
    ∃ a : Fin m → ι, ∀ v, (∀ i, A (a i) ⬝ᵥ v = 0) → v = 0 := by
  classical
  obtain ⟨κ,p,hp,hspan,hli⟩ := exists_linearIndependent' ℝ A
  let _ : Fintype κ := Fintype.ofInjective p hp
  have tight (v : Fin m → ℝ) (hv : ∀ i, A (p i) ⬝ᵥ v = 0) : v = 0 := by
    apply ker
    intro i
    have mem : A i ∈ Submodule.span ℝ (Set.range (A ∘ p)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    generalize A i = row at mem ⊢
    induction mem using Submodule.span_induction with
    | mem _ h => obtain ⟨j,rfl⟩ := h; exact hv j
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h g => rw [add_dotProduct,h,g,add_zero]
    | smul _ _ _ h => rw [smul_dotProduct,h,smul_zero]
  let M : Matrix κ (Fin m) ℝ := of (A ∘ p)
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => tight v (fun i => congrFun hv i)
  have he : Fintype.card (Fin m) = Fintype.card κ := by
    have hi := LinearMap.finrank_le_finrank_of_injective hinj
    have lo := hli.fintype_card_le_finrank
    rw [Module.finrank_pi,Module.finrank_pi] at hi
    rw [Module.finrank_pi] at lo
    exact le_antisymm hi lo
  let e := Fintype.equivOfCardEq he
  refine ⟨p ∘ e,fun v hv => tight v (fun i => ?_)⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hv j

def castRow (v : Fin m → ℤ) : Fin m → ℝ := fun i => (v i : ℝ)

theorem cramerBound {B : ℕ} (C : ι → Fin m → ℤ) (b : ι → ℤ)
    (hc : ∀ i j, |C i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (w : Fin m → ℝ) (hw : ∀ i, castRow (C i) ⬝ᵥ w = b i)
    (ker : ∀ v, (∀ i, castRow (C i) ⬝ᵥ v = 0) → v = 0) :
    ∃ (p : Fin m → ℤ) (r : ℝ), 0 < r ∧ castRow p = r • w ∧
      ∀ j, |p j| ≤ (m.factorial * B ^ m : ℕ) := by
  classical
  obtain ⟨a,ha⟩ := squareRows (castRow ∘ C) ker
  let A : Matrix (Fin m) (Fin m) ℤ := of (C ∘ a)
  let c : Fin m → ℤ := b ∘ a
  let φ := Int.castRingHom ℝ
  have det : φ A.det ≠ 0 := by
    rw [RingHom.map_det]
    intro h
    obtain ⟨v,hv,hz⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact hv (ha v (fun i => congrFun hz i))
  have eq : A.map φ *ᵥ w = fun i => φ (c i) := funext fun i => hw (a i)
  have sol : castRow (A.cramer c) = φ A.det • w := map_cramer_eq_det_smul φ eq
  have bd (j : Fin m) : |A.cramer c j| ≤ (m.factorial * B ^ m : ℕ) := by
    simpa only [Fintype.card_fin] using
      abs_cramer_le (A:=A) (b:=c) (fun i => hc (a i)) (fun i => hb (a i)) j
  rcases lt_or_gt_of_ne det with hn|hp
  · refine ⟨-A.cramer c,-φ A.det,neg_pos.mpr hn,?_,fun j => ?_⟩
    · rw [neg_smul,← sol]
      ext j
      simp [castRow]
    · simpa only [Pi.neg_apply,abs_neg] using bd j
  · exact ⟨_,_,hp,sol,bd⟩

end TriangleFree.Strong
