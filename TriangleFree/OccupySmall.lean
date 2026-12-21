-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyGroupBase

@[expose] public section

/-! Two singleton tags use the same total budget as one untagged
group. Two-tag groups have zero ordinary shift at every vertex. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n l : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {r s : Vec n}
    {X Y : Word l} {d : ι → Vec n} {tag : ι → Finset (Fin l)}
    {j k : ι} {v : Fin n} {z : Vec n} {q : ℕ}

theorem Short.bound (h : Short z q) : q ≤ 2 := by
  have pos : 0 ≤ ∑ v, |z v| := sum_nonneg fun _ _ => abs_nonneg _
  exact_mod_cast (show (q : ℚ) ≤ 2 by linarith [h.2])

theorem Short.off (h : Short z q) (ne : z v ≠ 0) : q < 2 := by
  have pos : 0 < ∑ v, |z v| :=
    lt_of_lt_of_le (abs_pos.mpr ne) (single_le_sum (f := fun i => |z i|)
      (fun i _ => abs_nonneg _) (mem_univ v))
  exact_mod_cast (show (q : ℚ) < 2 by linarith [h.2])

theorem Short.join (a : Short r 1) (b : Short s 1) : Step (r+s) := by
  refine ⟨fun i => ?_,?_⟩
  · obtain ⟨u,hu⟩ := a.1 i
    obtain ⟨w,hw⟩ := b.1 i
    exact ⟨u+w,by simp [hu,hw]⟩
  · have le : ∑ i, |(r+s) i| ≤ ∑ i, (|r i|+|s i|) := sum_le_sum fun i _ => abs_add_le _ _
    rw [sum_add_distrib] at le
    have ha := a.2
    have hb := b.2
    norm_num at ha hb
    linarith

theorem Balanced.join (a : Balanced r 1) (b : Balanced s 1) : EvenStep (r+s) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨w,hw⟩ := b
  refine ⟨u+w-1,?_⟩
  simp only [Pi.add_apply,sum_add_distrib,Int.cast_sub,Int.cast_add,Int.cast_one]
  norm_num at hu hw
  linarith

omit [DecidableEq ι] in
theorem Groups.negative (h : Groups r s X Y d tag)
    (lt : s v < r v) : ∃ i, d i v < 0 := by
  by_contra! no
  have pos : 0 ≤ (∑ i, d i) v := by rw [Finset.sum_apply]; exact sum_nonneg fun i _ => no i
  rw [h.total,Pi.sub_apply] at pos
  linarith

theorem Groups.two (h : Groups r s X Y d tag) (one : (tag j).card = 1)
    (two : (tag k).card = 1) (ne : k ≠ j) (lt : s v < r v) (neg : d j v < 0) :
    Step (d j + d k) ∧ (d j + d k) v < 0 ∧ Fits (d j + d k) (s-r) ∧
      (Pairable r → Pairable s → EvenStep (d j + d k)) := by
  have f := h.fits {j,k}
  rw [sum_pair ne.symm] at f
  have g : Fits (d k) (s-r) := by simpa using h.fits {k}
  have le := (g v).2
  rw [Pi.sub_apply,max_eq_left (sub_nonpos.mpr lt.le)] at le
  refine ⟨Short.join (one ▸ h.short j) (two ▸ h.short k),
    add_neg_of_neg_of_nonpos neg le,f,fun hr hs => ?_⟩
  exact Balanced.join (one ▸ h.even hr hs j) (two ▸ h.even hr hs k)

theorem Groups.reduce (h : Groups r s X Y d tag) (ne : k ≠ j)
    {D : Finset ι} (a : ∀ i, (tag i).card < 2 → (i ∈ D ↔ i=j ∨ i=k)) :
    ∑ i ∈ D, d i = d j + d k := by
  rw [← sum_pair ne.symm,← sum_filter_of_ne (s := D) (p := fun i => d i ≠ 0)
      (fun _ _ g => g),← sum_filter_of_ne (s := {j,k}) (p := fun i => d i ≠ 0)
      (fun _ _ g => g)]
  congr 1
  ext i
  rw [mem_filter,mem_filter,mem_insert,mem_singleton]
  by_cases eq : d i = 0
  · simp [eq]
  · obtain ⟨u,g⟩ := Function.ne_iff.mp eq
    rw [a i ((h.short i).off g)]

end TriangleFree.Forest.Tag
