-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAuxOpen

@[expose] public section

namespace TriangleFree.Graph
open Wiring Wiring.Panel Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {x y z : Transcript n m}
    {U V : Finset (Fin n)}

def twinSite (b : Bool) (v : Fin n) : Fin (n+n) :=
  if b then Fin.natAdd n v else Fin.castAdd n v

theorem aux_at (p : (auxiliary G).Pin) (b : Bool) (v : Fin n) :
    (auxiliary G).outlet p = some (twinSite b v) ↔
      (G.auxData p).1 = b ∧ (G.auxData p).2.1 = v := by
  rw [G.aux_outlet,auxPlace,twinSite]
  cases (G.auxData p).1 <;> cases b <;>
    simp [Fin.ext_iff] <;> omega

theorem aux_bit (M : Word m) (p : (auxiliary G).Pin) :
    (auxiliary G).pinBit (auxiliaryState G M) p =
      G.slots (G.double M) (G.auxData p).1 (G.auxData p).2.1 (G.auxData p).2.2 := by
  rcases p with ⟨e|v|w,j⟩ <;> change Fin 2 at j <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · change Fin m at e
    change M e = G.slots (G.double M) true (G.edge e).1 (Fin.castAdd 2 e)
    rw [G.slots_left]
    simp [DoubleWord.side]
  · change Fin m at e
    change M e = G.slots (G.double M) true (G.edge e).2 (Fin.castAdd 2 e)
    rw [G.slots_right]
    simp [DoubleWord.side]
  · exact (G.slots_slack (G.double M) false v 0).symm
  · exact (G.slots_slack (G.double M) true v 0).symm
  · exact (G.slots_slack (G.double M) false w 1).symm
  · exact (G.slots_slack (G.double M) true w 1).symm

theorem aux_sum_pins (f : (auxiliary G).Pin → ℚ) :
    (∑ p, f p) = (∑ e : Fin m, (f ⟨.inl e,(0 : Fin 2)⟩ + f ⟨.inl e,(1 : Fin 2)⟩)) +
      ((∑ v : Fin n, (f ⟨.inr (.inl v),(0 : Fin 2)⟩ + f ⟨.inr (.inl v),(1 : Fin 2)⟩)) +
       (∑ v : Fin n, (f ⟨.inr (.inr v),(0 : Fin 2)⟩ + f ⟨.inr (.inr v),(1 : Fin 2)⟩))) := by
  rw [Fintype.sum_sigma]
  change (∑ i : Fin m ⊕ Fin n ⊕ Fin n, ∑ j : Fin ((auxiliary G).cell i).width, f ⟨i,j⟩) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro e _
    exact Fin.sum_univ_two (fun j => f ⟨.inl e,j⟩)
  congr 1
  · apply sum_congr rfl
    intro v _
    exact Fin.sum_univ_two (fun j => f ⟨.inr (.inl v),j⟩)
  apply sum_congr rfl
  intro v _
  exact Fin.sum_univ_two (fun j => f ⟨.inr (.inr v),j⟩)

theorem aux_sum (v : Fin n) (b : Bool) (H : Fin (m+2) → ℚ)
    (off : ∀ i : Fin m, ¬ ((G.edge i).1 = v ∨ (G.edge i).2 = v) → H (Fin.castAdd 2 i) = 0) :
    (∑ p : (auxiliary G).Pin, if (auxiliary G).outlet p = some (twinSite b v)
      then H (G.auxData p).2.2 else 0) =
    (if b then ∑ i : Fin m, H (Fin.castAdd 2 i) else 0) +
      ∑ t : Fin 2, H (Fin.natAdd m t) := by
  simp only [aux_sum_pins,aux_at,auxData,Fin.sum_univ_two]
  congr 1
  · cases b
    · simp
    simp only [true_and,ite_true]
    apply sum_congr rfl
    intro i _
    by_cases h : (G.edge i).1 = v
    · subst v
      simp [(G.ordered i).ne.symm]
    by_cases j : (G.edge i).2 = v
    · simp [j,h]
    simp [off i (by simp [j,h])]
  cases b <;> simp

end TriangleFree.Graph
