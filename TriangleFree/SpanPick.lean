-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanBase

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k}
    {M : Word m} {ι : Fin k → Fin m} {v : Fin n} {U V : Finset (Fin n)}
    {x z : Transcript n m}

theorem span_count {E : Finset (Fin k)} {W : Word 2} (inj : Function.Injective ι)
    (same : ∀ i, H.edge i = G.edge (ι i))
    (eq : (∑ j, bit (W j)) = ∑ i ∈ E, H.incidence v i * bit (M (ι i))) :
    (∑ j, (W j).toNat) = (picked (G.slots (G.double M) false v) ∩
      E.image (fun i => Fin.castAdd 2 (ι i))).card := by
  let X := G.slots (G.double M) false v
  let t (i : Fin k) := Fin.castAdd 2 (ι i)
  have one : Function.Injective t := fun _ _ e => inj (Fin.castAdd_injective _ _ e)
  have pick : picked X ∩ E.image t = (E.image t).filter fun i => X i = true := by
    ext; simp [and_comm]
  change _ = (picked X ∩ E.image t).card
  rw [pick,card_filter,sum_image one.injOn]
  apply Nat.cast_injective (R := ℚ)
  have bits (a : Bool) : (a.toNat : ℚ) = bit a := by cases a <;> simp [bit]
  rw [Nat.cast_sum,Nat.cast_sum]
  simp only [bits,eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [X,t,Graph.incidence,same,Graph.star_old]
  split <;> simp [bit]

theorem span_block {E : Finset (Fin k)} {W : Word 2} (R : G.TurnRule M)
    (inj : Function.Injective ι)
    (hm : G.Feasible M) (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V)
    (labels : (∑ j, (W j).toNat) = (picked (G.slots (G.double M) false v) ∩
      E.image (fun i => Fin.castAdd 2 (ι i))).card) :
    let s := R.slot x v (E.image (fun i => Fin.castAdd 2 (ι i))) W
    (∀ j, s j ≠ 0 → |s j| = 1) ∧
    (∑ j, s j) = (∑ i ∈ E, (R.signs x v false (Fin.castAdd 2 (ι i)) : ℚ)) ∧
    (∑ j, sign W j * |s j|) = ∑ i ∈ E, diff (G.slots (G.double M) false v)
      (starSlots (answer x v) false) (Fin.castAdd 2 (ι i)) := by
  let s := R.slot x v (E.image (fun i => Fin.castAdd 2 (ι i))) W
  have one : Function.Injective (fun i => Fin.castAdd 2 (ι i)) :=
    fun _ _ e => inj (Fin.castAdd_injective _ _ e)
  have h := R.physical_slot (W := W) (u := s) hm c ok hv labels id
    Function.injective_id (fun _ => rfl) (fun _ => rfl)
  rw [image_id] at h
  have total := h.total
  have changes := h.changes
  rw [sum_image one.injOn] at total changes
  exact ⟨fun j => h.unit j (mem_univ _),total,changes⟩

theorem span_delta {E : Finset (Fin k)} (same : ∀ i, H.edge i = G.edge (ι i))
    (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) :
    (∑ i ∈ E, diff (G.slots (G.double M) false v)
      (starSlots (answer x v) false) (Fin.castAdd 2 (ι i))) =
      (∑ i ∈ E, H.incidence v i * bit (reported x (ι i))) -
      (∑ i ∈ E, H.incidence v i * bit (M (ι i))) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [diff,G.star_old,G.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),
    Graph.incidence,same]
  split <;> simp

end TriangleFree.Forest.Model.BookGates
