-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Valuation

@[expose] public section

/-!
Two gates on a two-wire cycle. The first two bits are joined in reverse
order. Gate A has one free bit, and the two other bits of B are wired
to fixed ones. We check the obstruction to restoring a cycle from
endpoint maximizing words alone, without any condition on the price path.
-/
namespace TriangleFree.Orientation

def a₀ : Word 3 := ![false, false, false]
def a₁ : Word 3 := ![true, true, false]
def a₂ : Word 3 := ![false, true, true]
def a₃ : Word 3 := ![true, false, true]
def b₀ : Word 4 := ![false, true, false, false]
def b₁ : Word 4 := ![true, false, false, false]
def b₂ : Word 4 := ![false, true, true, true]
def b₃ : Word 4 := ![false, false, true, false]
def b₄ : Word 4 := ![true, true, false, true]

def A : Finset (Word 3) := {a₀, a₁, a₂, a₃}
def B : Finset (Word 4) := {b₀, b₁, b₂, b₃, b₄}

def scoreA (X : Word 3) : ℚ := if X 2 then (if X 0 then -2 else -1) else 0
def scoreB (Y : Word 4) : ℚ := -asScalar (Y 2) - asScalar (Y 3)

theorem exchangeA : Exchange A scoreA := by
  unfold Exchange ExchangeAt
  decide +kernel

theorem exchangeB : Exchange B scoreB := by
  unfold Exchange ExchangeAt
  decide +kernel

/-- The cycle reference words are 000 and 0100. -/
def markA (X : Word 3) : Bool := X 0 != X 1
def markB (Y : Word 4) : Bool := Y 0 == Y 1

/-- Unit fee and a skew price of ten on each exterior wire. -/
def paidA (X : Word 3) : ℚ := scoreA X + asScalar (markA X)
def paidB (Y : Word 4) : ℚ :=
  scoreB Y + asScalar (markB Y) + 10 * (asScalar (Y 2) + asScalar (Y 3))

def Surviving (X : Word 3) (Y : Word 4) : Prop :=
  markA X ≠ markB Y ∧ Y 2 = true ∧ Y 3 = true

def Compatible (X : Word 3) (Y : Word 4) : Prop :=
  X 1 = Y 0 ∧ Y 1 = X 0 ∧ Y 2 = true ∧ Y 3 = true

/-- Two tight turns with one disagreement around the cycle. -/
theorem initial :
    (∀ X ∈ A, MaxWord A scoreA X ↔ X = a₀ ∨ X = a₁) ∧
    (∀ Y ∈ B, MaxWord B scoreB Y ↔ Y = b₀ ∨ Y = b₁) ∧
    flip a₀ 0 1 = a₁ ∧ flip b₀ 0 1 = b₁ ∧
    a₀ 1 = b₀ 0 ∧ b₀ 1 ≠ a₀ 0 ∧
    markA a₀ = false ∧ markB b₀ = false := by
  simp only [A, B, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  unfold MaxWord
  repeat' apply And.intro
  all_goals decide +kernel

theorem peaks :
    (∀ X ∈ A, MaxWord A paidA X ↔ X = a₀ ∨ X = a₁ ∨ X = a₂) ∧
    (∀ Y ∈ B, MaxWord B paidB Y ↔ Y = b₂) := by
  simp only [A, B, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  unfold MaxWord
  repeat' apply And.intro
  all_goals decide +kernel

/-- Each site has a maximizing zero witness and the active assignment agrees. -/
theorem endpoint :
    MaxWord A paidA a₀ ∧ markA a₀ = false ∧
    MaxWord A paidA a₂ ∧ markA a₂ = true ∧
    MaxWord B paidB b₂ ∧ markB b₂ = false ∧ Surviving a₂ b₂ := by
  unfold MaxWord Surviving
  decide +kernel

/-- No reverse orientation at B has the same exterior and zero mark. -/
theorem rigid_zero : ∀ Y ∈ B, Y 2 = b₂ 2 → Y 3 = b₂ 3 → markB Y = false → Y = b₂ := by
  decide +kernel

theorem unique_compatible : ∀ X ∈ A, ∀ Y ∈ B, Compatible X Y ↔ X = a₃ ∧ Y = b₂ := by
  unfold Compatible
  decide +kernel

theorem feasible :
    a₃ ∈ A ∧ b₂ ∈ B ∧ Compatible a₃ b₂ ∧ markA a₃ = markA a₂ ∧ a₃ 2 = a₂ 2 := by
  unfold Compatible
  decide +kernel

theorem no_lift :
    ¬ ∃ X Y, MaxWord A paidA X ∧ MaxWord B paidB Y ∧ Compatible X Y := by
  rintro ⟨X, Y, hx, hy, h⟩
  obtain ⟨rfl, rfl⟩ := (unique_compatible X hx.1 Y hy.1).mp h
  exact (by decide +kernel : ¬ (a₃ = a₀ ∨ a₃ = a₁ ∨ a₃ = a₂)) ((peaks.1 a₃ hx.1).mp hx)

/-- Subtract the dummy payments and the unit fee from the two peaks. -/
theorem gap :
    paidA a₂ = 0 ∧ paidB b₂ = 18 ∧ paidA a₃ = -1 ∧
    paidA a₂ + paidB b₂ - 2 * 10 - 1 = -3 ∧
    scoreA a₃ + scoreB b₂ = -4 := by
  decide +kernel

end TriangleFree.Orientation
