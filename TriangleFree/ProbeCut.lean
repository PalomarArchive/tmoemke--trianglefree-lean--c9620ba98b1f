-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeParity

@[expose] public section

/-! A test with net change two forces any two balanced parts of variation
at most two to saturate it in the same direction. At each compatible
test those parts must still have like signs. -/
namespace TriangleFree.Dual.SignedBits
variable {m : ℕ} {a b : Vec m} {U T : Finset (Fin m)}

def UnitCuts (a : Vec m) : Prop := ∀ T : Finset (Fin m), |∑ i ∈ T, a i| ≤ 1

theorem unitCuts_of_variation (total : ∑ i, a i = 0) (size : ∑ i, |a i| ≤ 2) :
    UnitCuts a := by
  intro T
  have c := T.sum_compl_add_sum a
  rw [total] at c
  have cs := T.sum_compl_add_sum (fun i => |a i|)
  have eq : ∑ i ∈ Tᶜ, a i = -(∑ i ∈ T, a i) := eq_neg_of_add_eq_zero_left c
  have left := Finset.abs_sum_le_sum_abs a Tᶜ
  rw [eq, abs_neg] at left
  linarith [Finset.abs_sum_le_sum_abs a T]

theorem UnitCuts.sub (h : UnitCuts a) (sub : T ⊆ U) :
    -(1:ℚ) ≤ (∑ i ∈ U, a i) - ∑ i ∈ T, a i ∧
    (∑ i ∈ U, a i) - ∑ i ∈ T, a i ≤ 1 := by
  have eq : ∑ i ∈ U \ T, a i = (∑ i ∈ U, a i) - ∑ i ∈ T, a i :=
    eq_sub_of_add_eq (Finset.sum_sdiff sub)
  rw [← eq]
  exact abs_le.mp (h _)

theorem UnitCuts.disjoint (h : UnitCuts a) (dis : Disjoint T U) :
    -(1:ℚ) ≤ (∑ i ∈ U, a i) + ∑ i ∈ T, a i ∧
    (∑ i ∈ U, a i) + ∑ i ∈ T, a i ≤ 1 := by
  rw [← Finset.sum_union dis.symm]
  exact abs_le.mp (h _)

theorem abs_add_like {x y : ℚ} (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    |x| + |y| = |x + y| := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy), neg_add]

theorem tight_laminar (ha : UnitCuts a) (hb : UnitCuts b)
    (tight : 2 ≤ |(∑ i ∈ U, a i) + ∑ i ∈ U, b i|)
    (lam : T ⊆ U ∨ U ⊆ T ∨ Disjoint T U) :
    |∑ i ∈ T, a i| + |∑ i ∈ T, b i| = |(∑ i ∈ T, a i) + ∑ i ∈ T, b i| := by
  have aU := abs_le.mp (ha U)
  have bU := abs_le.mp (hb U)
  apply abs_add_like
  rcases le_abs.mp tight with pos | neg
  · rcases lam with sub | sub | dis
    · have aT := ha.sub sub
      have bT := hb.sub sub
      left; constructor <;> linarith
    · have aT := ha.sub sub
      have bT := hb.sub sub
      left; constructor <;> linarith
    · have aT := ha.disjoint dis
      have bT := hb.disjoint dis
      right; constructor <;> linarith
  · rcases lam with sub | sub | dis
    · have aT := ha.sub sub
      have bT := hb.sub sub
      right; constructor <;> linarith
    · have aT := ha.sub sub
      have bT := hb.sub sub
      right; constructor <;> linarith
    · have aT := ha.disjoint dis
      have bT := hb.disjoint dis
      left; constructor <;> linarith

end TriangleFree.Dual.SignedBits
