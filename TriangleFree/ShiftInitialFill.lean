-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftInitialSlack
public import TriangleFree.ShiftFill

@[expose] public section

/-! The two slack profiles and the sum of edgeShift vectors total exactly the
difference between the requested reservations. After the conformal
selection, both outputs retain the capacity bound. -/
namespace TriangleFree.Forest
open Finset
variable {n m : ℕ} (G : Graph n m) {ι : Type} [Fintype ι]
    {i : Fin n} {r s : Vec n} {X Y : Word m}

theorem initial_fill (hr : ∀ v, ∃ t : ℕ, r v = t) (hs : ∀ v, ∃ t : ℕ, s v = t)
    (lt : s i < r i) (hx : ∀ v, G.degree X v + r v ≤ 2)
    (hy : ∀ v, G.degree Y v + s v ≤ 2) (d : ι → Vec n)
    (small : ∀ j, Step (d j)) (even : ∀ j, EvenStep (d j))
    (total : (∑ j, d j) = G.degree X - G.degree Y) :
    ∃ (U : Finset ι) (z : Vec n), Step z ∧ z i < 0 ∧ Fits z (s-r) ∧
      (Pairable r → Pairable s → EvenStep z) ∧
      (∀ v, (G.degree X - ∑ j ∈ U, d j) v + (r+z) v ≤ 2) ∧
      (∀ v, (G.degree Y + ∑ j ∈ U, d j) v + (s-z) v ≤ 2) := by
  have eq : (∑ j, d j) + remainderSlots G X r - remainderSlots G Y s = s - r := by
    rw [total]
    funext v
    simp only [remainderSlots,Pi.sub_apply,Pi.add_apply]
    ring
  obtain ⟨U,z,step,neg,fits,par,lo,hi⟩ :=
    fill small even (remainder_natural G hr hx) (remainder_natural G hs hy)
      (remainder_even_step G X) (remainder_even_step G Y) eq i lt
  refine ⟨U,z,step,neg,fits,par,?_,?_⟩
  · intro v
    have le := hi v
    unfold remainderSlots at le
    rw [Pi.sub_apply, Pi.add_apply]
    linarith
  · intro v
    have le := lo v
    unfold remainderSlots at le
    rw [Pi.add_apply, Pi.sub_apply]
    linarith

end TriangleFree.Forest
