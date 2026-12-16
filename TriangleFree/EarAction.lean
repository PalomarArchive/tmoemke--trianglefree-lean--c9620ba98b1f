-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleParity

@[expose] public section

/-! Lift a color-changing symmetry of the rim to a permutation fixing
the hub and the rest of the ambient graph. -/
namespace TriangleFree.Graph.Visible
open Finset
open scoped Classical
variable {α : Type*} {d : ℕ} {p : Fin d → α} {x : α}

noncomputable def actRim (p : Fin d → α) (π : Equiv.Perm (Fin d)) (y : α) : α :=
  if h : ∃ i, p i = y then p (π h.choose) else y

theorem on_rim (inj : Function.Injective p) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    actRim p π (p i) = p (π i) := by
  unfold actRim
  split
  next h => rw [inj h.choose_spec]
  next h => exact (h ⟨i,rfl⟩).elim

theorem undo_rim (inj : Function.Injective p) (π : Equiv.Perm (Fin d)) (y : α) :
    actRim p π.symm (actRim p π y) = y := by
  by_cases h : ∃ i, p i = y
  · obtain ⟨i,rfl⟩ := h
    rw [on_rim inj, on_rim inj, Equiv.symm_apply_apply]
  · simp [actRim,h]

noncomputable def extendRim (inj : Function.Injective p) (π : Equiv.Perm (Fin d)) :
    Equiv.Perm α where
  toFun := actRim p π
  invFun := actRim p π.symm
  left_inv := undo_rim inj π
  right_inv := undo_rim inj π.symm

variable [DecidableEq α] {S : Finset α} {E : α → α → Prop} {P : α → α → Bool}

theorem extend_rim_symmetry (sym : ∀ a b, E a b → E b a)
    (ends : ∀ a b, E a b → a ∈ S)
    (set : S = insert x (univ.image p)) (hub : ∀ i, E x (p i))
    (inj : Function.Injective p) (avoid : ∀ i, p i ≠ x) (π : Equiv.Perm (Fin d))
    (pres : ∀ i j, E (p i) (p j) ↔ E (p (π i)) (p (π j)))
    (deg : ∀ i, count P E S (p i) = count P E S (p (π i)))
    (diff : (∃ i, P x (p (π i)) ≠ P x (p i)) ∨
      ∃ i j, E (p i) (p j) ∧ P (p (π i)) (p (π j)) ≠ P (p i) (p j)) :
    ∃ f : Equiv.Perm α, (∀ a, a ∈ S ↔ f a ∈ S) ∧
      (∀ a b, E a b ↔ E (f a) (f b)) ∧ (∀ a ∈ S, count P E S a = count P E S (f a)) ∧
      ∃ a b, E a b ∧ P (f a) (f b) ≠ P a b := by
  let f := extendRim inj π
  have corner (i : Fin d) : f (p i) = p (π i) := on_rim inj π i
  have center : f x = x := by
    change actRim p π x = x
    simp [actRim,avoid]
  have mem (a) : a ∈ S ↔ a = x ∨ ∃ i, p i = a := by simp [set]
  have maps (a : α) : a ∈ S ↔ f a ∈ S := by
    rw [mem,mem]
    constructor
    · rintro (rfl|⟨i,rfl⟩)
      · exact .inl center
      · exact .inr ⟨π i,(corner i).symm⟩
    · rintro (eq|⟨i,eq⟩)
      · exact .inl (f.injective (eq.trans center.symm))
      · refine .inr ⟨π.symm i,f.injective ?_⟩
        rw [corner,Equiv.apply_symm_apply,eq]
  refine ⟨f,maps,?_,?_,?_⟩
  · intro a b
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · rcases (mem a).mp ha with rfl|⟨i,rfl⟩ <;> rcases (mem b).mp hb with rfl|⟨j,rfl⟩
        · rw [center]
        · rw [center,corner]
          exact iff_of_true (hub _) (hub _)
        · rw [center,corner]
          exact iff_of_true (sym _ _ (hub _)) (sym _ _ (hub _))
        · rw [corner,corner,pres i j]
      · exact iff_of_false (fun h => hb (ends _ _ (sym _ _ h)))
          (fun h => hb ((maps _).mpr (ends _ _ (sym _ _ h))))
    · exact iff_of_false (fun h => ha (ends _ _ h))
        (fun h => ha ((maps _).mpr (ends _ _ h)))
  · intro a ha
    rcases (mem a).mp ha with rfl|⟨i,rfl⟩
    · rw [center]
    · rw [corner,deg i]
  · rcases diff with ⟨i,ne⟩|⟨i,j,e,ne⟩
    · exact ⟨x,p i,hub i,by rwa [center,corner]⟩
    · exact ⟨p i,p j,e,by rwa [corner,corner]⟩

end TriangleFree.Graph.Visible
