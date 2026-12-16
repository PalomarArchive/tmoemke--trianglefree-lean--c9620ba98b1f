-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignTotals
public import TriangleFree.WireTriBlend

@[expose] public section

namespace TriangleFree.Wiring
open Finset Signs
variable {m : ℕ} {X Y : Word m} {z : Fin m → ℤ} {f : Fin m → Fin m}
    {g : Finset (Fin m)} {A : Word 2}

/-- The vertex calculation needs only the answers at this star and
the turns chosen there. There is no global second matching. -/
structure LocalTurn (X Y : Word m) (z : Fin m → ℤ) (f : Fin m → Fin m) : Prop where
  two : (univ.filter fun i => X i = true).card = 2
  turn : ∀ i, X i ≠ Y i → X (f i) = Y i ∧ Y (f i) = X i ∧ f (f i) = i ∧ z (f i) = -z i
  active : ∀ i, X i ≠ Y i → z i = 1 ∨ z i = -1
  off : ∀ i, X i = Y i → z i = 0

namespace LocalTurn
variable (h : LocalTurn X Y z f)

def exits (X Y : Word m) (f : Fin m → Fin m) (g : Finset (Fin m)) :=
  g.filter fun i => X i ≠ Y i ∧ f i ∉ g

def oldEnd (X : Word m) (f : Fin m → Fin m) (i : Fin m) :=
  if X i then i else f i

def picked (X : Word m) := univ.filter fun i => X i = true

@[simp] theorem picked_iff (i : Fin m) : i ∈ picked X ↔ X i = true := by simp [picked]

include h in
theorem oldEnd_mem {i : Fin m} (hi : X i ≠ Y i) : oldEnd X f i ∈ picked X := by
  rw [picked_iff,oldEnd]
  split
  · assumption
  next e =>
    rw [(h.turn i hi).1]
    exact Bool.eq_true_of_not_eq_false fun b => hi ((Bool.eq_false_iff.mpr e).trans b.symm)

include h in
theorem oldEnd_inj : Set.InjOn (oldEnd X f) (exits X Y f g) := by
  intro i hi j hj eq
  obtain ⟨mi,ci,ni⟩ := mem_filter.mp hi
  obtain ⟨mj,cj,nj⟩ := mem_filter.mp hj
  unfold oldEnd at eq
  split at eq <;> split at eq
  · exact eq
  · exact False.elim (nj (eq ▸ mi))
  · exact False.elim (ni (eq.symm ▸ mj))
  rw [← (h.turn i ci).2.2.1,eq,(h.turn j cj).2.2.1]

theorem reorder {U V : Word 2} (eq : (∑ j, (U j).toNat) = ∑ j, (V j).toNat) :
    ∃ p : Equiv.Perm (Fin 2), ∀ j, U (p j) = V j := by
  rw [Fin.sum_univ_two,Fin.sum_univ_two] at eq
  by_cases a : U 0 = V 0
  · refine ⟨Equiv.refl _,fun j => ?_⟩
    change U j = V j
    rw [a] at eq
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact a
    cases b : U 1 <;> cases c : V 1 <;> simp [b,c] at eq ⊢
  refine ⟨Equiv.swap 0 1,fun j => ?_⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [Equiv.swap_apply_left]
    cases p : U 0 <;> cases q : V 0 <;> cases r : U 1 <;> cases s : V 1 <;>
      simp [p,q,r,s] at a eq ⊢
  rw [Equiv.swap_apply_right]
  cases p : U 0 <;> cases q : V 0 <;> cases r : U 1 <;> cases s : V 1 <;>
    simp [p,q,r,s] at a eq ⊢

include h in
theorem place (labels : (∑ j, (A j).toNat) = (picked X ∩ g).card) :
    ∃ slot : Fin m → Fin 2, Set.InjOn slot (exits X Y f g) ∧
      ∀ i ∈ exits X Y f g, A (slot i) = X i := by
  obtain ⟨p,hp⟩ := reorder (labels.trans (occupied_count (picked X) g h.two).symm)
  refine ⟨fun i => p (numberSlot (picked X) g (oldEnd X f i)),?_,?_⟩
  · intro i hi j hj eq
    exact h.oldEnd_inj hi hj (numberSlot_inj _ _ h.two (h.oldEnd_mem (mem_filter.mp hi).2.1)
      (h.oldEnd_mem (mem_filter.mp hj).2.1) (p.injective eq))
  intro i hi
  obtain ⟨mi,ci,ni⟩ := mem_filter.mp hi
  rw [hp]
  apply Bool.eq_iff_iff.mpr
  rw [numberSlot_bit (picked X) g h.two (h.oldEnd_mem ci),oldEnd]
  split
  next e => exact iff_of_true mi e
  next e => exact iff_of_false ni e

end LocalTurn
end TriangleFree.Wiring
