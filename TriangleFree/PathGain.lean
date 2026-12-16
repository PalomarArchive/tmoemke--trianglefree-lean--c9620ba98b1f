-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalAux

@[expose] public section

/-!
Projecting both pairs preserves equality of coordinatewise xor.
If the reference output is zero the new fee can only increase
the sum for the exchanged pair.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {m : ℕ}

theorem projected_xor (s : ParitySite m) {X Y U V : Word m}
    (eq : ∀ j, xor (U j) (V j) = xor (X j) (Y j)) :
    ∀ j, xor (s.project U j) (s.project V j) = xor (s.project X j) (s.project Y j) := by
  intro j
  by_cases e : j = s.i
  · subst j
    have mix : ∀ a b c d r : Bool, xor (xor r (xor a b)) (xor r (xor c d)) =
        xor (xor a c) (xor b d) := by decide
    simp only [s.mark,mix,eq]
  by_cases d : j = s.j
  · simp [d,s.erased]
  simp only [s.outside _ e d,eq]

private theorem fee_gain {x y u v : Bool} {a : ℝ}
    (eq : xor u v = xor x y) (pos : 0 < a) (off : y = false) :
    a * asScalar x + a * asScalar y ≤ a * asScalar u + a * asScalar v := by
  subst y
  cases u <;> cases v <;> cases x <;> simp [asScalar] at eq ⊢
  exact pos.le

theorem Gain.project {h : Word m → ℝ} {Y : Word m} {a : ℝ} {s : ParitySite m}
    (good : Gain h (s.project Y)) (pos : 0 < a) (off : s.project Y s.i = false) :
    Gain (fun U => h (s.project U) + a * asScalar (s.project U s.i)) Y := by
  intro X U V eq
  have paired := projected_xor s eq
  have hg := good _ _ _ paired
  have ha := fee_gain (paired s.i) pos off
  linarith

end TriangleFree.Search.Position
