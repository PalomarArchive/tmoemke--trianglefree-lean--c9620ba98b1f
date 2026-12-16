-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBase

@[expose] public section

/-! Pair the leftover slots after accounting for both ordinary edges and
the accumulated occupancy valuation. Every subset of the resulting signed
columns respects both one-sided slack bounds. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n m : ℕ}

theorem residual_nat (G : Graph n m) (X : Word m) (a r : Vec n)
    (ha : ∀ v, ∃ t : ℕ, a v = t) (hr : ∀ v, ∃ t : ℕ, r v = t)
    (hx : ∀ v, G.degree X v + a v + r v ≤ 2) :
    ∀ v, ∃ t : ℕ, remainderSlots G X (a + r) v = t := by
  apply remainder_natural G
  · intro v
    obtain ⟨i,hi⟩ := ha v
    obtain ⟨j,hj⟩ := hr v
    exact ⟨i+j,by simp [hi,hj]⟩
  · intro v
    rw [Pi.add_apply,← add_assoc]
    exact hx v

theorem residual_even (G : Graph n m) (X : Word m) {a r : Vec n}
    (ea : EvenStep a) (hr : Pairable r) : EvenStep (remainderSlots G X (a + r)) := by
  obtain ⟨t,ht⟩ := remainder_even_step G X hr
  obtain ⟨u,hu⟩ := ea
  have eq : remainderSlots G X (a + r) = remainderSlots G X r - a := by
    funext v
    simp only [remainderSlots,Pi.sub_apply,Pi.add_apply]
    ring
  refine ⟨t-u,?_⟩
  simp only [eq,Pi.sub_apply,sum_sub_distrib,ht,hu,Int.cast_sub,mul_sub]

theorem residual_bounds {k l : ℕ} {a b : Vec n} {p : Fin k → Vec n} {q : Fin l → Vec n}
    (np : ∀ i v, 0 ≤ p i v) (hp : ∑ i, p i = a)
    (nq : ∀ i v, 0 ≤ q i v) (hq : ∑ i, q i = b)
    (D : Finset (Fin k ⊕ Fin l)) (v : Fin n) :
    let d := Sum.elim p (fun j => -q j)
    (∑ i ∈ D, d i) v ≤ a v ∧ -(∑ i ∈ D, d i) v ≤ b v := by
  let d := Sum.elim p (fun j => -q j)
  have eq : (∑ i ∈ D, d i) = (∑ i ∈ D.toLeft, p i) - ∑ i ∈ D.toRight, q i := by
    have e := sum_disjSum D.toLeft D.toRight d
    rw [toLeft_disjSum_toRight] at e
    rw [e,sub_eq_add_neg,← sum_neg_distrib]
    rfl
  change (∑ i ∈ D, d i) v ≤ a v ∧ -(∑ i ∈ D, d i) v ≤ b v
  rw [eq,Pi.sub_apply]
  obtain ⟨la,ha⟩ := fill_bounds np hp D.toLeft v
  obtain ⟨lb,hb⟩ := fill_bounds nq hq D.toRight v
  constructor <;> linarith

theorem slack {n m l : ℕ} (G : Graph n m) (X Y : Word m) (r s : Vec n)
    (f : Fin l → Fin n) (A C : Word l)
    (hr : ∀ v, ∃ t : ℕ, r v = t) (hs : ∀ v, ∃ t : ℕ, s v = t)
    (ha : ∀ v, ∃ t : ℕ, load f A v = t) (hc : ∀ v, ∃ t : ℕ, load f C v = t)
    (ea : EvenStep (load f A)) (ec : EvenStep (load f C))
    (hx : ∀ v, G.degree X v + load f A v + r v ≤ 2)
    (hy : ∀ v, G.degree Y v + load f C v + s v ≤ 2) :
    ∃ (ι : Type) (_inst : Fintype ι) (d : ι → Vec n),
      (G.degree X - G.degree Y) + (load f A - load f C) + (∑ i, d i) = s-r ∧
      (∀ i, Step (d i)) ∧ (Pairable r → Pairable s → ∀ i, EvenStep (d i)) ∧
      (∀ v, r v = 2 → ∀ i, d i v ≤ 0) ∧ (∀ v, s v = 2 → ∀ i, 0 ≤ d i v) ∧
      ∀ (D : Finset ι) v, (∑ i ∈ D, d i) v ≤ 2 - G.degree X v - load f A v - r v ∧
        -(∑ i ∈ D, d i) v ≤ 2 - G.degree Y v - load f C v - s v := by
  obtain ⟨k,p,hp,np,sp,ep⟩ := slack_partition _ (residual_nat G X _ _ ha hr hx)
  obtain ⟨j,q,hq,nq,sq,eq⟩ := slack_partition _ (residual_nat G Y _ _ hc hs hy)
  let d := Sum.elim p (fun i => -q i)
  have bounds (D : Finset (Fin k ⊕ Fin j)) (v : Fin n) :
      (∑ i ∈ D, d i) v ≤ 2 - G.degree X v - load f A v - r v ∧
      -(∑ i ∈ D, d i) v ≤ 2 - G.degree Y v - load f C v - s v := by
    simpa only [remainderSlots,Pi.add_apply,← sub_sub,d] using residual_bounds np hp nq hq D v
  refine ⟨Fin k ⊕ Fin j,inferInstance,d,?_,?_,?_,?_,?_,bounds⟩
  · rw [Fintype.sum_sum_type]
    simp only [d,Sum.elim_inl,Sum.elim_inr,hp,sum_neg_distrib,hq]
    funext v
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,remainderSlots]
    ring
  · rintro (i|i)
    · exact sp i
    · exact (sq i).negate
  · intro pa pc
    rintro (i|i)
    · exact ep (residual_even G X ea pa) i
    · exact (eq (residual_even G Y ec pc) i).negate
  · intro v h i
    have b := (bounds {i} v).1
    rw [sum_singleton,h] at b
    obtain ⟨u,hu⟩ := ha v
    obtain ⟨w,hw⟩ := degree_nat G X v
    linarith [Nat.cast_nonneg (α := ℚ) w,Nat.cast_nonneg (α := ℚ) u]
  · intro v h i
    have b := (bounds {i} v).2
    rw [sum_singleton,h] at b
    obtain ⟨u,hu⟩ := hc v
    obtain ⟨w,hw⟩ := degree_nat G Y v
    linarith [Nat.cast_nonneg (α := ℚ) w,Nat.cast_nonneg (α := ℚ) u]

end TriangleFree.Forest.Tag
