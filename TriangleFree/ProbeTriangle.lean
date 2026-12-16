-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarExchange

@[expose] public section

/-! The seven admissible degree triples of an ordinary triangle. An
exchange is first chosen on counts. If the second occurrence is at
the same vertex and has the same color, two excess units are required. -/
namespace TriangleFree.TriangleGate
open Finset

abbrev Counts := Fin 3 → ℤ

def triple (a b c : ℤ) : Counts := fun i =>
  if i = 0 then a else if i = 1 then b else c

def valid (x : Counts) : Prop :=
  (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨
  (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 0) ∨
  (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1) ∨
  (x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 1) ∨
  (x 0 = 2 ∧ x 1 = 1 ∧ x 2 = 1) ∨
  (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 1) ∨
  (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 2)

instance (x : Counts) : Decidable (valid x) := by unfold valid; infer_instance

theorem triple_ext {x : Counts} {a b c : ℤ} (h : x 0 = a ∧ x 1 = b ∧ x 2 = c) :
    x = triple a b c := by
  funext i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem list_valid {x : Counts} (h : valid x) :
    x = triple 0 0 0 ∨ x = triple 1 1 0 ∨ x = triple 1 0 1 ∨ x = triple 0 1 1 ∨
    x = triple 2 1 1 ∨ x = triple 1 2 1 ∨ x = triple 1 1 2 := by
  exact h.imp triple_ext (fun h => h.imp triple_ext (fun h => h.imp triple_ext
    (fun h => h.imp triple_ext (fun h => h.imp triple_ext (fun h =>
    h.imp triple_ext triple_ext)))))

def direction (d : Bool) : ℤ := if d then 1 else -1

def shift (x : Counts) (a b : Fin 3) (p q : Bool) : Counts :=
  fun c => x c - (if a = c then direction p else 0) - (if b = c then direction q else 0)

def enough (x y : Counts) (a b : Fin 3) (d : Bool) : Prop :=
  if d then y b + (if a = b then 1 else 0) < x b else x b < y b

instance (x y : Counts) (a b : Fin 3) (d : Bool) : Decidable (enough x y a b d) := by
  unfold enough
  infer_instance

set_option maxHeartbeats 800000 in
theorem transfer {x y : Counts} (hx : valid x) (hy : valid y) :
    ∀ a : Fin 3, y a < x a → ∃ b : Fin 3, ∃ d : Bool, enough x y a b d ∧
      valid (shift x a b true d) ∧ valid (shift y a b false (!d)) := by
  rcases list_valid hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases list_valid hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end TriangleFree.TriangleGate
