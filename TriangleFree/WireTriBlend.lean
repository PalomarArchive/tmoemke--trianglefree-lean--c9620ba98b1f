-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTri

@[expose] public section

/-! A changed edge or occupied slot has exactly one owner trail. Its
contribution to every linear statistic adds over any subcollection. -/
namespace TriangleFree.Wiring
open Finset TriangleFree.Dual
variable {E : Type} [DecidableEq E] {m : ℕ}

def blend (X Y : Word m) (t : Fin m → E) (J : Finset E) : Word m :=
  fun i => if t i ∈ J then Y i else X i

variable (X Y : Word m) (t : Fin m → E) (J : Finset E)

theorem blend_stat {R : Type} [AddCommGroup R] (i : Fin m) (r : Bool → R) :
    r (blend X Y t J i) - r (X i) =
      ∑ j ∈ J, (r (blend X Y t {j} i) - r (X i)) := by
  have item (j : E) :
      r (blend X Y t {j} i) - r (X i) = if t i = j then r (Y i) - r (X i) else 0 := by
    by_cases h : t i = j <;> simp [blend,h]
  rw [sum_congr rfl (fun j _ => item j),sum_ite_eq]
  by_cases h : t i ∈ J <;> simp [blend,h]

theorem blend_value (w : Vec m) :
    value w (blend X Y t J) - value w X =
      ∑ j ∈ J, (value w (blend X Y t {j}) - value w X) := by
  simp only [value,← sum_sub_distrib]
  rw [sum_comm (s := J)]
  exact sum_congr rfl fun i _ => blend_stat X Y t J i (fun b => w i * bit b)

theorem blend_loads (r : Fin m → Fin 3) (v : Fin 3) :
    TriangleGate.loads r (blend X Y t J) v - TriangleGate.loads r X v =
      ∑ j ∈ J, (TriangleGate.loads r (blend X Y t {j}) v - TriangleGate.loads r X v) := by
  simp only [TriangleGate.loads,← sum_sub_distrib]
  rw [sum_comm (s := J)]
  exact sum_congr rfl fun i _ =>
    blend_stat X Y t J i (fun b => if r i = v then (b.toNat : ℤ) else 0)

theorem blend_realizes {f g : E → Fin m}
    (each : ∀ j ∈ J, Trails.Realizes f g {j} X (blend X Y t {j})) :
    Trails.Realizes f g J X (blend X Y t J) := by
  intro i
  have single (j : E) (hj : j ∈ J) := each j hj i
  simp only [parity,sum_singleton,Trails.net,Int.cast_sum] at single ⊢
  exact (blend_stat X Y t J i (fun b => if b then (1 : ZMod 2) else 0)).trans
    (sum_congr rfl single)

theorem blend_ends {f g : E → Fin m} {j : E}
    (ends : ∀ i, (t i = j ∧ X i ≠ Y i) ↔ (i = f j ∨ i = g j) ∧ f j ≠ g j) :
    Trails.Realizes f g {j} X (blend X Y t {j}) := by
  intro i
  have change : (if blend X Y t {j} i then (1 : ZMod 2) else 0) -
      (if X i then 1 else 0) = if t i = j ∧ X i ≠ Y i then 1 else 0 := by
    by_cases eq : t i = j <;> cases a : X i <;> cases b : Y i <;>
      simp [blend,a,b,eq]
  simp only [parity,sum_singleton,change,ends,Trails.net,Trails.below,singleton_subset_iff,
    mem_singleton]
  by_cases same : f j = g j
  · simp [same]
  by_cases h : i = f j
  · subst i
    simp [same,Ne.symm same]
  by_cases h' : i = g j
  · subst i
    simp [same]
  simp [h,Ne.symm h,h',Ne.symm h']

end TriangleFree.Wiring
