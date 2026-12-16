-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireBookFill
public import TriangleFree.WireCloseLocalBalance

@[expose] public section

namespace TriangleFree.Wiring.BookPanel
open Finset
open scoped Classical
variable {k r : ℕ} (Q : BookPanel k r) {i : ↥Q.T} {C : Cell}

/-- The two paid slots keep their indices when a book panel occurs
inside a larger panel. -/
def coordinate (eq : C = Q.cell (.inr i)) : Fin (r+2) → Fin C.width :=
  Fin.cast (congrArg Cell.width eq.symm)

def slotPort (eq : C = Q.cell (.inr i)) (b : Fin 2) : Fin C.width :=
  Q.coordinate eq (Fin.natAdd r b)

def hubMask (eq : C = Q.cell (.inr i)) (j : Fin C.width) : Prop :=
  Q.allowed (Fin.cast (congrArg Cell.width eq) j)

def slotPrice (eq : C = Q.cell (.inr i)) : Vec C.width :=
  fun j => ∑ b : Fin 2, if j = Q.slotPort eq b then Q.rate i.val else 0

theorem hub_domain (eq : C = Q.cell (.inr i)) :
    C.S = evenWords (Q.hubMask eq) := by
  subst C
  rfl

theorem hub_mask_of_live (eq : C = Q.cell (.inr i)) (j : Fin C.width)
    (live : ∀ e : Fin r, e ∉ Q.E → j ≠ Q.coordinate eq (Fin.castAdd 2 e)) :
    Q.hubMask eq j := by
  subst C
  change Fin (r+2) at j
  change Q.allowed j
  revert live
  refine Fin.addCases ?_ ?_ j
  · intro e live
    rw [allowed,Fin.append_left]
    exact by_contra fun h => live e h rfl
  · intro b _
    simp [allowed]

theorem priced_slot (eq : C = Q.cell (.inr i)) {j : Fin C.width}
    (h : Q.slotPrice eq j ≠ 0) : ∃ b, j = Q.slotPort eq b := by
  by_contra! no
  exact h (sum_eq_zero fun b _ => ite_eq_right (no b))

theorem hub_value (eq : C = Q.cell (.inr i)) (Y : Word C.width) :
    C.F Y = value (Q.slotPrice eq) Y := by
  have formula : value (Q.slotPrice eq) Y =
      ∑ b : Fin 2, Q.rate i.val * bit (Y (Q.slotPort eq b)) := by
    unfold value slotPrice
    simp only [sum_mul]
    rw [sum_comm]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  rw [formula]
  subst C
  change Word (r+2) at Y
  change value (Q.prices i.val) Y = ∑ b : Fin 2, Q.rate i.val * bit (Y (Fin.natAdd r b))
  rw [value,Fin.sum_univ_add]
  simp only [prices,Fin.append_left,Fin.append_right,zero_mul,sum_const_zero,zero_add]

theorem hub_change (eq : C = Q.cell (.inr i)) (Y : Word C.width)
    (s : Vec C.width) (u : Word 2)
    (size : ∀ b, |s (Q.slotPort eq b)| = |bit (u b) - bit (Y (Q.slotPort eq b))|) :
    (∑ j, Q.slotPrice eq j * sign Y j * |s j|) =
      Q.rate i.val * ((∑ b, bit (u b)) - ∑ b, bit (Y (Q.slotPort eq b))) := by
  unfold slotPrice
  simp only [sum_mul]
  rw [sum_comm,mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  rw [mul_assoc,Panel.Charts.change_abs _ _ _ (size b),mul_sub]

end TriangleFree.Wiring.BookPanel

namespace TriangleFree.Wiring.Panel.Charts
open Finset Graph TriangleFree.Dual
open scoped Classical
variable {n m k a r : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
  (D : P.Charts G M w) {X : P.State} {v : P.I} (Q : BookPanel a r) {i : ↥Q.T}

/-- A hub needs to read only its two priced slots. The credit depends
on their aggregate occupation, in either order. The other incident
books need only satisfy the fixed-port rule at unused indices. -/
theorem hub_local (eq : P.cell v = Q.cell (.inr i)) (ref : X v ∈ (P.cell v).S)
    (dead : ∀ e : Fin r, e ∉ Q.E →
      P.mate ⟨v,Q.coordinate eq (Fin.castAdd 2 e)⟩ = ⟨v,Q.coordinate eq (Fin.castAdd 2 e)⟩)
    (seen : ∀ b, D.see v ⟨v,Q.slotPort eq b⟩)
    (changes : ∀ x, D.Valid v x → ∃ u : Word 2,
      (∀ b, |D.signal v x ⟨v,Q.slotPort eq b⟩| =
        |bit (u b) - bit (X v (Q.slotPort eq b))|) ∧
      D.credit v x ≤ Q.rate i.val * ((∑ b, bit (u b)) - ∑ b, bit (X v (Q.slotPort eq b)))) :
    D.Local X v := by
  refine .affine (Q.slotPrice eq) 0 ?_ (fun Y _ => by rw [Q.hub_value eq,zero_add]) ?_ ?_
  · have live (j) (active : P.mate ⟨v,j⟩ ≠ ⟨v,j⟩) : Q.hubMask eq j := by
      apply Q.hub_mask_of_live
      rintro e he rfl
      exact active (dead e he)
    intro l j ne hl hj
    rw [Q.hub_domain eq] at ref ⊢
    exact even_flip _ ref ne (live _ hl) (live _ hj)
  · intro j jp
    obtain ⟨b,rfl⟩ := Q.priced_slot eq jp
    exact seen b
  intro x hx
  obtain ⟨u,size,pay⟩ := changes x hx
  exact pay.trans_eq (Q.hub_change eq (X v) (fun j => D.signal v x ⟨v,j⟩) u size).symm

end TriangleFree.Wiring.Panel.Charts
