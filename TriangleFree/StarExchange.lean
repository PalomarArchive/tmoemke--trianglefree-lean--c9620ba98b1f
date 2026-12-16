-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeBits

@[expose] public section

/-! A graph star is the basis family of a uniform rank-two matroid on
its allowed positions. Padding positions are fixed to zero. -/
namespace TriangleFree.Dual
open Finset
variable {m : ℕ} {ok : Fin m → Prop} {X Y : Word m} {i j : Fin m}

theorem TwoBits.opposed (x : TwoBits ok X) (y : TwoBits ok Y)
    (hi : X i = true) (yi : Y i = false) : ∃ j, X j = false ∧ Y j = true := by
  by_contra! h
  have lt : (∑ j, bit (Y j)) < ∑ j, bit (X j) := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,by simp [bit,hi,yi]⟩
    cases hx : X j
    · simp [bit,h j hx]
    · cases Y j <;> simp [bit]
  rw [x.2, y.2] at lt
  exact lt_irrefl _ lt

theorem TwoBits.move (x : TwoBits ok X) (y : TwoBits ok Y)
    (hi : X i = true) (hj : X j = false) (yj : Y j = true) :
    TwoBits ok (flip X i j) := by
  have ne : i ≠ j := by rintro rfl; simp [hi] at hj
  constructor
  · intro l hl
    by_cases h : l = i
    · simp [flip,h,hi] at hl
    by_cases g : l = j
    · exact g.symm ▸ y.1 _ yj
    · exact x.1 _ (by simpa [flip,h,g] using hl)
  · have eq (l : Fin m) : bit (flip X i j l) = bit (X l) -
        (if l = i then 1 else 0) + (if l = j then 1 else 0) := by
      by_cases h : l = i
      · simp [flip,h,ne,hi,bit]
      by_cases g : l = j
      · simp [flip,g,ne.symm,hj,bit]
      simp [flip,h,g]
    simp [eq,sum_add_distrib,sum_sub_distrib,x.2]

theorem flip_preserves_value (w : Vec m) (hi : X i ≠ Y i) (hj : X j ≠ Y j) :
    value w X + value w Y = value w (flip X i j) + value w (flip Y i j) := by
  unfold value
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases h : l = i ∨ l = j
  · have ne : X l ≠ Y l := h.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj)
    simp only [flip,h,↓reduceIte]
    cases a : X l <;> cases b : Y l <;> simp [bit,a,b] at ne ⊢
  · simp [flip,h]

theorem two_exchange {S : Finset (Word m)} (dom : ∀ X, X ∈ S ↔ TwoBits ok X)
    (w : Vec m) : Exchange S (value w) := by
  intro X hx Y hy i ne
  have x := (dom _).mp hx
  have y := (dom _).mp hy
  have swap (U : Word m) (i j : Fin m) : flip U i j = flip U j i := by
    funext l
    simp [flip, or_comm]
  cases a : X i <;> cases b : Y i
  · exact (ne (a.trans b.symm)).elim
  · obtain ⟨j,yj,xj⟩ := y.opposed x b a
    have d : X j ≠ Y j := by simp [xj,yj]
    exact ⟨j,by rintro rfl; simp [xj] at a,d,
      (dom _).mpr (by rw [swap X]; exact x.move y xj a b),
      (dom _).mpr (y.move x b yj xj),(flip_preserves_value w ne d).le⟩
  · obtain ⟨j,xj,yj⟩ := x.opposed y a b
    have d : X j ≠ Y j := by simp [xj,yj]
    exact ⟨j,by rintro rfl; simp [xj] at a,d,
      (dom _).mpr (x.move y a xj yj),
      (dom _).mpr (by rw [swap Y]; exact y.move x yj b a),
      (flip_preserves_value w ne d).le⟩
  · exact (ne (a.trans b.symm)).elim

end TriangleFree.Dual
