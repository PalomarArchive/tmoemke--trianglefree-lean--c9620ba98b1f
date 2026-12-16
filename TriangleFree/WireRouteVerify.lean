-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireRoute

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Graph Finset
open scoped Classical
variable {n m : ℕ} {D : Panel n} {G : Graph n m} {M : Word m} {w : Vec m}
namespace Routing
variable (R : D.Routing G) (L : D.Layout G w)

variable {Z : D.State}

def first (G : Graph n m) (i : D.I) : (D.complete G).I := .inl (.inl i)

def rest (D : Panel n) (i : (auxiliary G).I) : (D.complete G).I := .inl (.inr i)

def physical (D : Panel n) (G : Graph n m) (v : Fin (n+n)) : (D.complete G).I := .inr v

theorem unpriced (D : Panel n) (G : Graph n m) (i : (auxiliary G).I) :
    (D.complete G).cell (rest D i) = edgeCell 0 := by
  rcases i with e|v|v <;> rfl

/-- Only the original first-copy gates need a payment proof. At a physical
site it suffices to check unit changes, signed balance, and equal numbers
of insertions and removals. Each auxiliary edge just needs balance. -/
structure Checked (M : Word m) (Z : D.State) extends R.Compatible L M where
  localData : ∀ i, (R.charts L M).Local (D.reference G M Z) (first G i)
  split : ∀ i, (R.charts L M).Flow (first G i)
  auxiliary_zero : ∀ i x, (R.charts L M).Valid (rest D (G := G) i) x →
    (∑ j, R.signal x ⟨rest D i,j⟩) = 0
  balanced : ∀ v x, (R.charts L M).Valid (physical D G v) x →
    (∑ j, R.signal x ⟨physical D G v,j⟩) = 0
  unit : ∀ v x, (R.charts L M).Valid (physical D G v) x → ∀ j,
    R.signal x ⟨physical D G v,j⟩ ≠ 0 → |R.signal x ⟨physical D G v,j⟩| = 1
  changes : ∀ v x, (R.charts L M).Valid (physical D G v) x →
    (∑ j, sign ((D.reference G M Z) (physical D G v)) j *
      |R.signal x ⟨physical D G v,j⟩|) = 0

theorem flows (ok : R.Checked L M Z) : ∀ i, (R.charts L M).Flow i := by
  rintro ((i|u)|v)
  · exact ok.split i
  · exact (R.charts L M).flow_of_balance (rest D (G := G) u) (fun _ => rfl) (ok.auxiliary_zero u)
  exact (R.charts L M).flow_of_balance (physical D G v) (fun _ => rfl) (ok.balanced v)

theorem locals (ok : R.Checked L M Z) (hx : (D.complete G).Valid (D.reference G M Z)) :
    ∀ i, (R.charts L M).Local (D.reference G M Z) i := by
  rintro ((i|u)|v)
  · exact ok.localData i
  · exact (R.charts L M).unpriced_local (unpriced D G u) (hx.1 _) (fun _ _ => le_rfl)
  let F := R.flows L ok
  have good := (R.charts L M).install_consistent (R.aligned L ok.toCompatible) F
  apply ((R.charts L M).install_local F).mp
  exact Charts.Consistent.physical_local (Q := D.doubled G) good v hx
    (fun _ => rfl) (fun _ => rfl) (ok.unit v) (ok.changes v) (fun _ _ => le_rfl)

theorem compile [Nonempty (D.complete G).I] (ok : R.Checked L M Z)
    (hx : (D.complete G).Valid (D.reference G M Z))
    (best : ∀ Y, (D.complete G).Valid Y →
      (D.complete G).score Y ≤ (D.complete G).score (D.reference G M Z)) :
    ∃ J : G.ChartPlan M w (D.complete G).gates (D.complete G).arity, J.Consistent ∧ ∀ i, J.Local i :=
  (R.charts L M).compile_aligned hx best (R.aligned L ok.toCompatible) (R.flows L ok)
    (R.locals L ok hx)

end Routing
end TriangleFree.Wiring.Panel
