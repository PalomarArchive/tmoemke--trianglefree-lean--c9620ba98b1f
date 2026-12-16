-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnMotion
public import TriangleFree.WireCross

@[expose] public section

namespace TriangleFree.Wiring.LocalTurn
open Finset
open scoped Classical
variable {r : ℕ} {X Y : Word r} {f : Fin r → Fin r} {z : Fin r → ℤ}
    {g : Finset (Fin r)} {A : Word 2}

/-- A physical reader and a gate reader need the *same* placement.
Use only their common star, group and reference bits to select it. -/
noncomputable def slotSignal (X Y : Word r) (z : Fin r → ℤ) (f : Fin r → Fin r)
    (g : Finset (Fin r)) (A : Word 2) : Fin 2 → ℚ :=
  if h : Nonempty (Placement X Y f g A) then (Classical.choice h).signal z else 0

theorem slot_witness (turn : LocalTurn X Y z f)
    (labels : (∑ j, (A j).toNat) = (picked X ∩ g).card) :
    ∃ P : Placement X Y f g A, slotSignal X Y z f g A = P.signal z := by
  have h := turn.placement labels
  exact ⟨Classical.choice h,dite_eq_left h⟩

end TriangleFree.Wiring.LocalTurn


namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}
variable {K L : TurnKey n m} {a : Star m}
namespace TurnRule
variable (R : G.TurnRule M)
open Wiring LocalTurn

noncomputable def slot (x : Transcript n m) (v : Fin n) (g : Finset (Fin (m+2)))
    (A : Word 2) : Fin 2 → ℚ :=
  slotSignal (G.slots (G.double M) false v) (starSlots (answer x v) false)
    (R.signs x v false) (R.turns x v false) g A

theorem slot_same (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) : R.slot x v = R.slot z v := by
  funext g A
  rw [slot,slot,answer_same c ok hv,R.signs_same c ok hv,R.turns_same c ok hv]

theorem slot_joint {U' V' : Finset (Fin n)} (ok : G.Admissible M z)
    (l : G.Completed M U V x z) (r : G.Completed M U' V' y z)
    (hl : v ∈ G.centers M (reported x) U V)
    (hr : v ∈ G.centers M (reported y) U' V') :
    R.slot x v = R.slot y v :=
  (R.slot_same l ok hl).trans (R.slot_same r ok hr).symm

end TurnRule
end TriangleFree.Graph
