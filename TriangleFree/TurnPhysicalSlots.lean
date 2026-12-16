-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPhysical
public import TriangleFree.TurnSlots

@[expose] public section

/-! The canonical two-port reader, an individual ordinary edge, and
a group with no incident edge all satisfy the same accounting identity. -/
namespace TriangleFree.Graph.TurnRule
open Finset Query Wiring LocalTurn
variable {n m q : ℕ} {G : Graph n m} {M : Word m} {x z : Transcript n m}
    {U V : Finset (Fin n)} {v : Fin n} {W : Word q} {u : Vec q}
    (R : G.TurnRule M) (hm : G.Feasible M) (c : G.Completed M U V x z)
    (ok : G.Admissible M z) (hv : v ∈ G.centers M (reported x) U V)

include hm c ok hv

theorem physical_slot {g : Finset (Fin (m+2))} {A : Word 2}
    (labels : (∑ j, (A j).toNat) = (picked (G.slots (G.double M) false v) ∩ g).card)
    (p : Fin 2 → Fin q) (inj : Function.Injective p)
    (old : ∀ j, W (p j) = A j) (signal : ∀ j, u (p j) = R.slot x v g A j) :
    Physical (G.slots (G.double M) false v) (starSlots (answer x v) false)
      (R.signs x v false) W u g (univ.image p) := by
  have h := (R.motion hm c ok hv false).1
  obtain ⟨P,eq⟩ := slot_witness h labels
  exact h.physical_placed P p inj old fun j => (signal j).trans (congrFun eq j)

theorem physical_edge {i : Fin m} {j : Fin q}
    (hit : (G.edge i).1 = v ∨ (G.edge i).2 = v)
    (old : W j = M i) (signal : u j = R.signs x v false (Fin.castAdd 2 i)) :
    Physical (G.slots (G.double M) false v) (starSlots (answer x v) false)
      (R.signs x v false) W u {Fin.castAdd 2 i} {j} := by
  apply (R.motion hm c ok hv false).1.physical_single _ signal
  rw [G.star_old,ite_eq_left hit,old]

theorem physical_missing {g : Finset (Fin (m+2))}
    (miss : ∀ a ∈ g, ∃ i : Fin m, a = Fin.castAdd 2 i ∧
      ¬((G.edge i).1 = v ∨ (G.edge i).2 = v)) :
    Physical (G.slots (G.double M) false v) (starSlots (answer x v) false)
      (R.signs x v false) W u g ∅ := by
  refine (R.motion hm c ok hv false).1.physical_inactive ?_ (by simp)
  intro a ha
  obtain ⟨i,rfl,away⟩ := miss a ha
  rw [G.star_old,G.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),
    ite_eq_right away,ite_eq_right away]

end TriangleFree.Graph.TurnRule
