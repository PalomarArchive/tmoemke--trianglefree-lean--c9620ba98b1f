-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireStar

@[expose] public section

namespace TriangleFree.Wiring
open Finset Signs
variable {m : ℕ} {X Y : Word m} {z : Fin m → ℤ} {f : Fin m → Fin m}
    {g : Finset (Fin m)} {A : Word 2}
namespace LocalTurn
variable (h : LocalTurn X Y z f)

/- Cancellation only requires intact turns inside this group. A crossing
may be selected independently of the incidence in the other group. -/
include h in
theorem reduce (g : Finset (Fin m)) (a : Fin m → ℚ)
    (off : ∀ i, X i = Y i → a i = 0)
    (opp : ∀ i ∈ g, X i ≠ Y i → f i ∈ g → a (f i) = -a i) :
    ∑ i ∈ g, a i = ∑ i ∈ exits X Y f g, a i := by
  let T := g.filter fun i => X i ≠ Y i
  have sub : ∑ i ∈ T, a i = ∑ i ∈ g, a i := by
    refine sum_subset (filter_subset _ _) fun i hi out => off _ ?_
    exact of_not_not fun ne => out (mem_filter.mpr ⟨hi,ne⟩)
  let W := T.filter fun i => f i ∈ g
  have zero : ∑ i ∈ W, a i = 0 := by
    refine sum_involution (fun i _ => f i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨mem,inside⟩ := mem_filter.mp hi
      obtain ⟨mi,ci⟩ := mem_filter.mp mem
      rw [opp _ mi ci inside,add_neg_cancel]
    · intro i hi _ eq
      have ci := (mem_filter.mp (mem_filter.mp hi).1).2
      exact ci ((congrArg X eq).symm.trans (h.turn i ci).1)
    · intro i hi
      obtain ⟨mem,inside⟩ := mem_filter.mp hi
      obtain ⟨mi,ci⟩ := mem_filter.mp mem
      obtain ⟨u,v,inv,_⟩ := h.turn i ci
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨inside,by rw [u,v]; exact ci.symm⟩,by rw [inv]; exact mi⟩
    intro i hi
    exact (h.turn i (mem_filter.mp (mem_filter.mp hi).1).2).2.2.1
  rw [← sub,← sum_filter_add_sum_filter_not T (fun i => f i ∈ g),zero,zero_add]
  simp only [T,filter_filter,exits]

structure Placement (X Y : Word m) (f : Fin m → Fin m) (g : Finset (Fin m)) (A : Word 2) where
  slot : Fin m → Fin 2
  inj : Set.InjOn slot (exits X Y f g)
  bit_eq : ∀ i ∈ exits X Y f g, A (slot i) = X i

include h in
theorem placement (labels : (∑ j, (A j).toNat) = (picked X ∩ g).card) :
    Nonempty (Placement X Y f g A) := by
  obtain ⟨s,a,b⟩ := h.place labels
  exact ⟨⟨s,a,b⟩⟩

namespace Placement
variable (P : Placement X Y f g A)

def used := (exits X Y f g).image P.slot

def nextWord : Word 2 := fun j => if j ∈ P.used then !(A j) else A j

theorem next_at {i : Fin m} (hi : i ∈ exits X Y f g) : P.nextWord (P.slot i) = Y i := by
  rw [nextWord,ite_eq_left (show P.slot i ∈ P.used from mem_image_of_mem _ hi),P.bit_eq i hi]
  have ne := (mem_filter.mp hi).2.1
  cases a : X i <;> cases b : Y i <;> simp [a,b] at ne ⊢

def signal (z : Fin m → ℤ) (j : Fin 2) : ℚ :=
  ∑ i ∈ exits X Y f g, if P.slot i = j then (z i : ℚ) else 0

theorem at_slot {i : Fin m} (hi : i ∈ exits X Y f g) :
    P.signal z (P.slot i) = (z i : ℚ) := by
  rw [signal,sum_eq_single_of_mem i hi,ite_eq_left rfl]
  exact fun j hj ne => ite_eq_right (fun eq => ne (P.inj hj hi eq))

include h in
theorem magnitude (j : Fin 2) : |P.signal z j| = |diff A P.nextWord j| := by
  by_cases hj : j ∈ P.used
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [P.at_slot hi,diff,P.bit_eq _ hi,P.next_at hi]
    have ne := (mem_filter.mp hi).2.1
    rcases h.active i ne with e|e <;> rw [e] <;> cases a : X i <;> cases b : Y i <;>
      simp [bit,a,b] at ne ⊢
  have zero : P.signal z j = 0 := sum_eq_zero fun i hi =>
    ite_eq_right fun eq => hj (mem_image.mpr ⟨i,hi,eq⟩)
  rw [zero,diff,nextWord,ite_eq_right hj,sub_self]

include h in
theorem signal_sum : ∑ j, P.signal z j = ∑ i ∈ g, (z i : ℚ) := by
  have eq := h.reduce g (fun i => (z i : ℚ)) (by intro i e; simp [h.off i e])
    (by intro i _ ne _; simp [(h.turn i ne).2.2.2])
  rw [eq]
  unfold signal
  rw [sum_comm]
  simp

end Placement
end LocalTurn
end TriangleFree.Wiring
