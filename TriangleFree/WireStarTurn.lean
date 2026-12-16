-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireStar
public import TriangleFree.SignComplete

@[expose] public section

/-! Complete a disjoint prescription from the two words and signs at a
single vertex. Unchanged positions are fixed. -/
namespace TriangleFree.Wiring
open Finset Signs
variable {m : ℕ} {X Y : Word m} {z : Fin m → ℤ} {R : Fin m → Fin m → Prop}

private theorem true_count (X : Word m) :
    (∑ i, (X i).toNat) = (univ.filter fun i => X i = true).card := by
  rw [card_filter]
  exact sum_congr rfl fun i _ => by cases X i <;> simp

private theorem color_units (hx : (univ.filter fun i => X i = true).card = 2)
    (hy : (univ.filter fun i => Y i = true).card = 2) :
    Units (univ.filter fun i => X i ≠ Y i)
      (fun i => (Y i).toNat - ((X i).toNat : ℤ)) := by
  constructor
  · intro i hi
    have ne := (mem_filter.mp hi).2
    cases a : X i <;> cases b : Y i <;> simp [a,b] at ne ⊢
  · rw [sum_subset (subset_univ _)]
    · rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,true_count,true_count,hy,hx,sub_self]
    intro i _ h
    simp only [mem_filter,mem_univ,true_and,not_not] at h
    rw [h,sub_self]

theorem local_turn (hx : (univ.filter fun i => X i = true).card = 2)
    (hy : (univ.filter fun i => Y i = true).card = 2)
    (hz : Units (univ.filter fun i => X i ≠ Y i) z)
    (off : ∀ i, X i = Y i → z i = 0)
    (pres : Prescription R)
    (compatible : ∀ i j, R i j → X i ≠ Y i ∧ X j = Y i ∧ Y j = X i ∧ z j = -z i) :
    ∃ f, LocalTurn X Y z f ∧ (∀ i j, R i j → f i = j) ∧ (∀ i, X i = Y i → f i = i) := by
  let s := univ.filter fun i => X i ≠ Y i
  have mem (i) : i ∈ s ↔ X i ≠ Y i := by simp [s]
  obtain ⟨f,pairs,keep⟩ := (color_units hx hy).complete hz pres (by
    intro i _ j _ ij
    obtain ⟨_,u,v,t⟩ := compatible i j ij
    exact ⟨by rw [u,v,neg_sub],t⟩)
  let F (i : Fin m) := if X i = Y i then i else f i
  refine ⟨F,⟨hx,?_,fun i hi => hz.unit i ((mem i).mpr hi),off⟩,?_,?_⟩
  · intro i hi
    obtain ⟨hj,inv,_,color,sign⟩ := pairs i ((mem i).mpr hi)
    have ne := (mem (f i)).mp hj
    have fi : F i = f i := ite_eq_right hi
    have fj : F (f i) = f (f i) := ite_eq_right ne
    rw [fi,fj]
    refine ⟨?_,?_,inv,sign⟩ <;>
      cases a : X i <;> cases b : Y i <;> cases c : X (f i) <;> cases d : Y (f i) <;>
      simp [a,b,c,d] at hi ne color ⊢
  · intro i j ij
    have a := (compatible i j ij).1
    have b := (compatible j i (pres.swap ij)).1
    exact (ite_eq_right a).trans (keep i ((mem i).mpr a) j ((mem j).mpr b) ij)
  · exact fun _ h => ite_eq_left h

end TriangleFree.Wiring
