-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftFuse
public import TriangleFree.ShiftSlack
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! Add signed slack packets to a family of degree changes before
coarsening. Removing the slack packets afterwards leaves a genuine
subfamily and a residual bounded by the two original slack vectors. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ} {ι : Type} [Fintype ι] {d : ι → Vec n} {a b r s : Vec n}

theorem Step.negate (h : Step a) : Step (-a) := by
  constructor
  · intro j
    obtain ⟨t,ht⟩ := h.1 j
    exact ⟨-t,by simp [ht]⟩
  · simpa only [Pi.neg_apply,abs_neg] using h.2

theorem EvenStep.negate (h : EvenStep a) : EvenStep (-a) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨-t, by simp only [Pi.neg_apply,sum_neg_distrib,ht,Int.cast_neg,mul_neg]⟩

theorem fill_bounds (nn : ∀ j v, 0 ≤ d j v) (total : ∑ j, d j = a)
    (U : Finset ι) (v : Fin n) : 0 ≤ (∑ j ∈ U, d j) v ∧ (∑ j ∈ U, d j) v ≤ a v := by
  rw [← total,Finset.sum_apply,Finset.sum_apply]
  exact ⟨sum_nonneg fun j _ => nn j v,
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => nn j v⟩

theorem fill (small : ∀ j, Step (d j)) (even : ∀ j, EvenStep (d j))
    (ha : ∀ v, ∃ t : ℕ, a v = t) (hb : ∀ v, ∃ t : ℕ, b v = t)
    (ea : Pairable r → EvenStep a) (eb : Pairable s → EvenStep b)
    (eq : (∑ j, d j) + a - b = s - r) (i : Fin n) (lt : s i < r i) :
    ∃ (U : Finset ι) (z : Vec n), Step z ∧ z i < 0 ∧ Fits z (s-r) ∧
      (Pairable r → Pairable s → EvenStep z) ∧
      (∀ v, - b v ≤ z v - (∑ u ∈ U, d u) v) ∧
      (∀ v, z v - (∑ u ∈ U, d u) v ≤ a v) := by
  obtain ⟨k,p,hp,np,sp,ep⟩ := slack_partition a ha
  obtain ⟨l,q,hq,nq,sq,eq'⟩ := slack_partition b hb
  let f : ι ⊕ Fin k ⊕ Fin l → Vec n := Sum.elim d (Sum.elim p fun j => -q j)
  have short : ∀ j, Step (f j) := by
    rintro (j | j | j)
    · exact small j
    · exact sp j
    · exact (sq j).negate
  have total : ∑ j, f j = s - r := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change (∑ j, d j) + ((∑ j, p j) + ∑ j, -q j) = s - r
    rw [hp,sum_neg_distrib,hq,← add_assoc,← sub_eq_add_neg,eq]
  have neg : (∑ j, f j) i < 0 := by rw [total,Pi.sub_apply]; exact sub_neg.mpr lt
  obtain ⟨U,step,hit,fits,parity⟩ := fuse short i neg
  rw [total] at fits
  have split : ∑ j ∈ U, f j =
      (∑ j ∈ U.toLeft, d j) + ((∑ j ∈ U.toRight.toLeft, p j) -
        ∑ j ∈ U.toRight.toRight, q j) := by
    have e := sum_disjSum U.toLeft U.toRight f
    rw [toLeft_disjSum_toRight] at e
    have g := sum_disjSum U.toRight.toLeft U.toRight.toRight (fun j => f (.inr j))
    rw [toLeft_disjSum_toRight] at g
    rw [e,g,sub_eq_add_neg,← sum_neg_distrib]
    rfl
  refine ⟨U.toLeft,_,step,hit,fits,?_,?_,?_⟩
  · intro hr hs
    apply parity
    rintro (j | j | j)
    · exact even j
    · exact ep (ea hr) j
    · exact (eq' (eb hs) j).negate
  · intro v
    rw [split,Pi.add_apply,Pi.sub_apply]
    linarith [(fill_bounds np hp U.toRight.toLeft v).1, (fill_bounds nq hq U.toRight.toRight v).2]
  · intro v
    rw [split,Pi.add_apply,Pi.sub_apply]
    linarith [(fill_bounds np hp U.toRight.toLeft v).2, (fill_bounds nq hq U.toRight.toRight v).1]

end TriangleFree.Forest
