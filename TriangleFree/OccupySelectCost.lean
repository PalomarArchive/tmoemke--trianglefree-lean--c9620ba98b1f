-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Shifts

@[expose] public section

/-! Charge a whole group at one representative bit. The same price
vector works for both selections, even if they make different decisions
on groups of size two. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {l : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def feeAt (T : Finset (Fin l)) (c : ℚ) (a : Fin l) : ℚ :=
  if h : T.Nonempty then
    if a = h.choose then c else 0
  else 0

noncomputable def groupPrice (tag : ι → Finset (Fin l))
    (c : ι → ℚ) : Prices ℚ l := fun a => ∑ i, feeAt (tag i) (c i) a

variable {X A : Word l} {tag : ι → Finset (Fin l)} {D : Finset ι}

omit [Fintype ι] in
theorem feeAt_sum (i : ι) (c : ℚ)
    (sel : ∀ a ∈ tag i, A a ≠ X a ↔ i ∈ D)
    (empty : tag i = ∅ → i ∉ D) :
    (∑ a, if A a ≠ X a then feeAt (tag i) c a else 0) =
      if i ∈ D then c else 0 := by
  by_cases h : (tag i).Nonempty
  · rw [sum_eq_single_of_mem h.choose (mem_univ _)]
    · simp only [sel h.choose h.choose_spec, feeAt,dite_eq_left h,ite_true]
    · intro a _ ne
      simp only [feeAt,dite_eq_left h,ite_eq_right ne,ite_self]
  · have d := empty (not_nonempty_iff_eq_empty.mp h)
    simp [feeAt,h,d]

theorem groupPrice_sum (c : ι → ℚ)
    (sel : ∀ i, ∀ a ∈ tag i, A a ≠ X a ↔ i ∈ D)
    (empty : ∀ i, tag i = ∅ → i ∉ D) :
    (∑ a, if A a ≠ X a then groupPrice tag c a else 0) = ∑ i ∈ D, c i := by
  have cost (i : ι) := feeAt_sum i (c i) (sel i) (empty i)
  calc
    _ = ∑ a, ∑ i, if A a ≠ X a then feeAt (tag i) (c i) a else 0 := by
      exact sum_congr rfl fun a _ => by by_cases h : A a ≠ X a <;> simp [h,groupPrice]
    _ = _ := by
      rw [sum_comm]
      simp only [cost,← sum_filter]
      simp

end TriangleFree.Forest.Tag
