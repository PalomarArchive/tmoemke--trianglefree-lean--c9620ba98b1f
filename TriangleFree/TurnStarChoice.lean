-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAnswer
public import TriangleFree.WireStarTurn

@[expose] public section

/-! A single choice of a completed turn map for each pair of words,
sign vector and prescription. Charts agreeing on these inputs use the
same map, regardless of the record witnessing the inputs. -/
namespace TriangleFree.Graph
open Finset Wiring
open scoped Classical
variable {n m : ℕ}

def ExtendsTurns (X Y : Word m) (z : Fin m → ℤ) (R : Fin m → Fin m → Prop)
    (f : Fin m → Fin m) : Prop :=
  LocalTurn X Y z f ∧ (∀ i j, R i j → f i = j) ∧ (∀ i, X i = Y i → f i = i)

noncomputable def starChoice (X Y : Word m) (z : Fin m → ℤ) (R : Fin m → Fin m → Prop) :
    Fin m → Fin m :=
  if h : ∃ f, ExtendsTurns X Y z R f then h.choose else id

theorem starChoice_spec {X Y : Word m} {z : Fin m → ℤ} {R : Fin m → Fin m → Prop}
    (hx : (univ.filter fun i => X i = true).card = 2)
    (hy : (univ.filter fun i => Y i = true).card = 2)
    (active : ∀ i, X i ≠ Y i → z i = 1 ∨ z i = -1)
    (off : ∀ i, X i = Y i → z i = 0)
    (bal : ∑ i, z i = 0)
    (pres : Signs.Prescription R)
    (compatible : ∀ i j, R i j → X i ≠ Y i ∧ X j = Y i ∧ Y j = X i ∧ z j = -z i) :
    ExtendsTurns X Y z R (starChoice X Y z R) := by
  have hz : Signs.Units (univ.filter fun i => X i ≠ Y i) z := by
    refine ⟨fun i hi => active i (mem_filter.mp hi).2,?_⟩
    rw [← bal]
    exact sum_subset (subset_univ _) fun i _ no =>
      off i (of_not_not fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩))
  have good : ∃ f, ExtendsTurns X Y z R f := local_turn hx hy hz off pres compatible
  rw [starChoice,dite_eq_left good]
  exact good.choose_spec

variable (G : Graph n m) {M : Word m} {s : Transcript n m} {v : Fin n} {a : Star m}

theorem star_turn (hm : G.Feasible M) (ok : G.starOK s) (ha : (v,a) ∈ s)
    (b : Bool) (z : Fin (m+2) → ℤ) (R : Fin (m+2) → Fin (m+2) → Prop)
    (active : ∀ i, G.slots (G.double M) b v i ≠ starSlots a b i → z i = 1 ∨ z i = -1)
    (off : ∀ i, G.slots (G.double M) b v i = starSlots a b i → z i = 0)
    (bal : ∑ i, z i = 0)
    (pres : Signs.Prescription R)
    (compatible : ∀ i j, R i j →
      G.slots (G.double M) b v i ≠ starSlots a b i ∧
      G.slots (G.double M) b v j = starSlots a b i ∧
      starSlots a b j = G.slots (G.double M) b v i ∧ z j = -z i) :
    let X := G.slots (G.double M) b v
    let Y := starSlots a b
    LocalTurn X Y z (starChoice X Y z R) ∧ (∀ i j, R i j → starChoice X Y z R i = j) ∧
      ∀ i, X i = Y i → starChoice X Y z R i = i :=
  starChoice_spec (G.star_old_two hm b v) (G.star_new_two ok ha b) active off bal pres compatible

end TriangleFree.Graph
