-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleDeficit

@[expose] public section

/-! A small reflection test. The bits r i and s i are the spoke at i
and the outgoing rim edge at i. A reflection preserves the degree list,
but need not preserve which edges have the first color. -/
namespace TriangleFree.Graph.Visible.Wheel
variable {d : ℕ}

def succ (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def pred (i : Fin d) : Fin d :=
  ⟨(i.val + d - 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def rev (k i : Fin d) : Fin d :=
  ⟨(k.val + d - i.val) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def Adj (i j : Fin d) := (i.val+1)%d = j.val ∨ (j.val+1)%d = i.val

instance (i j : Fin d) : Decidable (Adj i j) := by unfold Adj; infer_instance

def degree (r s : Fin d → Bool) (i : Fin d) : ℕ :=
  (r i).toNat + (s i).toNat + (s (pred i)).toNat

def Valid (r s : Fin d → Bool) : Prop :=
  (∑ i, (r i).toNat) ≤ 2 ∧ d ≤ (∑ i, (r i).toNat) + 2 ∧
  ∀ i, 1 ≤ degree r s i ∧ degree r s i ≤ 2 ∧ ¬(r i = r (succ i) ∧ r i = s i)

instance (r s : Fin d → Bool) : Decidable (Valid r s) := by unfold Valid; infer_instance

def Reflects (r s : Fin d → Bool) : Prop :=
  ∃ k : Fin d, (∀ i, degree r s i = degree r s (rev k i)) ∧
    ((∃ i, r (rev k i) ≠ r i) ∨ ∃ i, s (rev k (succ i)) ≠ s i)

instance (r s : Fin d → Bool) : Decidable (Reflects r s) := by unfold Reflects; infer_instance

def bits (a b c e : Bool) (i : Fin d) :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else e

set_option maxHeartbeats 1500000 in
theorem k4 : ∀ a b c e f g : Bool, Valid (bits (d := 3) a b c false) (bits e f g false) →
    Reflects (bits (d := 3) a b c false) (bits e f g false) := by decide

set_option maxHeartbeats 3000000 in
theorem w4 : ∀ a b c e f g h j : Bool, Valid (bits (d := 4) a b c e) (bits f g h j) →
    Reflects (bits (d := 4) a b c e) (bits f g h j) := by decide

theorem reflects (lo : 3 ≤ d) (hi : d ≤ 4) (r s : Fin d → Bool) :
    Valid r s → Reflects r s := by
  rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl
  · have eq (z : Fin 3 → Bool) : z = bits (z 0) (z 1) (z 2) false := by
      funext i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
    rw [eq r,eq s]
    exact k4 _ _ _ _ _ _
  · have eq (z : Fin 4 → Bool) : z = bits (z 0) (z 1) (z 2) (z 3) := by
      funext i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with
        rfl | rfl | rfl | rfl <;> rfl
    rw [eq r,eq s]
    exact w4 _ _ _ _ _ _ _ _

theorem geometry (lo : 3 ≤ d) (hi : d ≤ 4) :
    (∀ i : Fin d, pred i ≠ succ i ∧ succ (pred i) = i ∧
      ∀ j, Adj i j ↔ j = succ i ∨ j = pred i) ∧
    (∀ k : Fin d, Function.Involutive (rev k) ∧ (∀ i, succ (rev k (succ i)) = rev k i) ∧
      ∀ i j, Adj i j ↔ Adj (rev k i) (rev k j)) := by
  unfold Function.Involutive
  rcases (show d = 3 ∨ d = 4 by omega) with rfl | rfl <;> decide

end TriangleFree.Graph.Visible.Wheel
