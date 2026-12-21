-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBitsBase

@[expose] public section

/-! A changed occupancy bit contributes a signed unit vector and exactly
one terminal. Unchanged bits give zero columns with empty tags. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n l : ℕ}

def bitDelta (f : Fin l → Fin n) (X Y : Word l) (a : Fin l) : Vec n :=
  fun v => slot (f a) v * (bit (X a) - bit (Y a))

def bitTag (X Y : Word l) (a : Fin l) : Finset (Fin l) :=
  if X a = Y a then ∅ else {a}

theorem bitTag_iff (X Y : Word l) (i a : Fin l) :
    a ∈ bitTag X Y i ↔ a = i ∧ X a ≠ Y a := by
  by_cases e : a = i
  · subst i; by_cases q : X a = Y a <;> simp [bitTag,q]
  · by_cases q : X i = Y i <;> simp [bitTag,e,q]

theorem bitDelta_unit (f : Fin l → Fin n) (X Y : Word l) (a : Fin l) :
    Short (bitDelta f X Y a) (bitTag X Y a).card ∧
    Balanced (bitDelta f X Y a) (bitTag X Y a).card := by
  constructor
  · constructor
    · intro v
      by_cases h : v = f a
      · cases x : X a <;> cases y : Y a
        · exact ⟨0,by simp [bitDelta,x,y,bit]⟩
        · exact ⟨-1,by simp [bitDelta,x,y,bit,slot,h]⟩
        · exact ⟨1,by simp [bitDelta,x,y,bit,slot,h]⟩
        · exact ⟨0,by simp [bitDelta,x,y,bit]⟩
      exact ⟨0,by simp [bitDelta,slot,h]⟩
    · cases x : X a <;> cases y : Y a <;>
        norm_num [bitDelta,bitTag,x,y,bit,slot,abs_mul,apply_ite abs]
  · cases x : X a <;> cases y : Y a
    · exact ⟨0,by simp [bitDelta,bitTag,x,y,bit]⟩
    · exact ⟨0,by simp [bitDelta,bitTag,x,y,bit,slot]⟩
    · exact ⟨1,by norm_num [bitDelta,bitTag,x,y,bit,slot]⟩
    · exact ⟨0,by simp [bitDelta,bitTag,x,y,bit]⟩

theorem bitDelta_sum (f : Fin l → Fin n) (X Y : Word l) :
    ∑ i, bitDelta f X Y i = load f X - load f Y := by
  funext v
  simp [bitDelta,load,Finset.sum_apply,mul_sub,sum_sub_distrib]

theorem bitDelta_changed (f : Fin l → Fin n) {X Y A C : Word l} {D E : Finset (Fin l)}
    (h : Changed (bitTag X Y) X Y A C D E) :
    load f A = load f X - ∑ i ∈ D, bitDelta f X Y i ∧
    load f C = load f Y + ∑ i ∈ E, bitDelta f X Y i := by
  have opt (a : Fin l) :
      bitDelta f X A a = (if a ∈ D then bitDelta f X Y a else 0) ∧
      bitDelta f C Y a = (if a ∈ E then bitDelta f X Y a else 0) := by
    by_cases xy : X a = Y a
    · obtain ⟨u,v⟩ := h.1 a xy
      constructor
      · split <;> (funext i; simp [bitDelta,u,xy])
      · by_cases k : a ∈ E
        · funext i; simp [bitDelta,v,xy,k]
        · funext i; simp [bitDelta,v,k]
    obtain ⟨u,v⟩ := h.2 a a ((bitTag_iff _ _ _ _).mpr ⟨rfl,xy⟩)
    have opp (b c d : Bool) (x : b ≠ c) (y : d ≠ b) : d = c := by
      cases b <;> cases c <;> cases d <;> first | rfl | contradiction
    constructor
    · by_cases d : a ∈ D
      · funext i; simp [bitDelta,d,opp _ _ _ xy (u.mpr d)]
      · funext i; simp [bitDelta,d,not_not.mp (mt u.mp d)]
    · by_cases e : a ∈ E
      · funext i; simp [bitDelta,e,opp _ _ _ (Ne.symm xy) (v.mpr e)]
      · funext i; simp [bitDelta,e,not_not.mp (mt v.mp e)]
  have l := bitDelta_sum f X A
  have r := bitDelta_sum f C Y
  rw [sum_congr rfl (fun a _ => (opt a).1),← sum_filter] at l
  rw [sum_congr rfl (fun a _ => (opt a).2),← sum_filter] at r
  simp only [filter_mem_eq_inter,univ_inter] at l r
  rw [l,r,sub_sub_cancel,add_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem bits (f : Fin l → Fin n) (X Y : Word l) (r s : Vec n)
    (lx : ∀ v, r v = 2 → load f X v = 0)
    (ly : ∀ v, s v = 2 → load f Y v = 0) :
    ∃ (ι : Type) (_inst : Fintype ι) (d : ι → Vec n) (tag : ι → Finset (Fin l)),
      (∀ a, (∃ i, a ∈ tag i) ↔ X a ≠ Y a) ∧
      (∀ i j a, a ∈ tag i → a ∈ tag j → i = j) ∧
      (∑ i, d i) = load f X - load f Y ∧
      (∀ i, Short (d i) (tag i).card) ∧
      (∀ i, Balanced (d i) (tag i).card) ∧
      (∀ v, r v = 2 → ∀ i, d i v ≤ 0) ∧
      (∀ v, s v = 2 → ∀ i, 0 ≤ d i v) ∧
      ∀ (D E : Finset ι) (A C : Word l), Changed tag X Y A C D E →
        load f A = load f X - ∑ i ∈ D, d i ∧ load f C = load f Y + ∑ i ∈ E, d i := by
  refine ⟨Fin l,inferInstance,bitDelta f X Y,bitTag X Y,?_,?_,bitDelta_sum f X Y,
    fun i => (bitDelta_unit f X Y i).1,fun i => (bitDelta_unit f X Y i).2,?_,?_,
    fun _ _ _ _ h => bitDelta_changed f h⟩
  · intro a
    simp [bitTag_iff]
  · intro i j a hi hj
    exact ((bitTag_iff _ _ _ _).mp hi).1.symm.trans ((bitTag_iff _ _ _ _).mp hj).1
  · intro v full i
    rw [bitDelta,mul_sub,load_miss f X v (lx _ full) i,sub_nonpos]
    exact mul_nonneg (slot_nonneg _ _) (by cases Y i <;> simp [bit])
  · intro v full i
    rw [bitDelta,mul_sub,load_miss f Y v (ly _ full) i,sub_zero]
    exact mul_nonneg (slot_nonneg _ _) (by cases X i <;> simp [bit])

end TriangleFree.Forest.Tag
