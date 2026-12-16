-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompileCharts
public import TriangleFree.WireCompilePieces
public import TriangleFree.WireCompileTwin

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual Graph
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
namespace Charts
variable (D : P.Charts G M w)

/-- All cross-chart obligations when gate balance is supplied separately.
The unused field D.part may be zero and the compiler replaces it by the
simultaneously chosen disaggregations. -/
structure Aligned : Prop where
  agree : ∀ z, G.Admissible M z → ∀ p c, D.see c p → ∀ x y,
    D.Sees (D.reader p) x z → D.Sees c y z → D.signal (D.reader p) x p = D.signal c y p
  paired : ∀ z, G.Admissible M z → ∀ p x y,
    D.Sees (D.reader p) x z → D.Sees (D.reader (P.mate p)) y z →
      D.signal (D.reader (P.mate p)) y (P.mate p) = -D.signal (D.reader p) x p
  pay : ∀ i x, D.Valid i x →
    (∑ e, D.coeff i e * (bit (reported x e) - bit (M e))) +
      ∑ j, D.transfer i j x ≤ D.credit i x
  reverse : ∀ z, G.Admissible M z → ∀ i j x y,
    D.Sees i x z → D.Sees j y z → D.transfer i j x = -D.transfer j i y

/-- Installing the terms first permits use of consistency when checking
a physical gate. All local charts, signals and payments stay unchanged. -/
noncomputable def install (flow : ∀ v, D.Flow v) : P.Charts G M w :=
  {D with part := fun v => (flow v).choose}

theorem install_consistent (ok : D.Aligned) (flow : ∀ v, D.Flow v) :
    (D.install flow).Consistent :=
  ⟨ok.agree,ok.paired,fun z hz v => (flow v).choose_spec.1 z hz,
    fun z hz v => (flow v).choose_spec.2 z hz,ok.pay,ok.reverse⟩

theorem install_local {X : P.State} {i : P.I} (flow : ∀ v, D.Flow v) :
    (D.install flow).Local X i ↔ D.Local X i := by
  constructor <;> intro data <;> cases data with
  | two seen allowed dom p score Y valid bal size pays =>
    exact .two seen allowed dom p score Y valid bal size pays
  | trails seen works => exact .trails seen works
  | affine p b changes score seen pays => exact .affine p b changes score seen pays

theorem choose_parts {X : P.State} (ok : D.Aligned) (flow : ∀ v, D.Flow v)
    (localData : ∀ v, D.Local X v) :
    ∃ E : P.Charts G M w, E.Consistent ∧ ∀ v, E.Local X v :=
  ⟨D.install flow,D.install_consistent ok flow,fun v => (D.install_local flow).mpr (localData v)⟩

variable [Nonempty P.I] {X : P.State} (hx : P.Valid X)
    (best : ∀ Y, P.Valid Y → P.score Y ≤ P.score X)

include hx best in
theorem compile_aligned (ok : D.Aligned) (flow : ∀ v, D.Flow v)
    (localData : ∀ v, D.Local X v) :
    ∃ J : G.ChartPlan M w P.gates P.arity, J.Consistent ∧ ∀ i, J.Local i := by
  obtain ⟨E,good,works⟩ := D.choose_parts ok flow localData
  exact E.compile hx best good works

end Charts
end TriangleFree.Wiring.Panel
