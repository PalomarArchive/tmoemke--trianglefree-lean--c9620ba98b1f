-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCloseState

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset
open scoped Classical
variable {n : ℕ} (P : Panel n)

theorem close_valid {X : P.State} (hx : P.Valid X) (sat : ∀ i, P.load X i = 2) :
    P.close.Valid (P.closeState X) := by
  constructor
  · intro i
    change P.I ⊕ Fin n at i
    cases i with
    | inl i => exact hx.1 i
    | inr v => exact (P.siteWord_valid X v).mpr (sat v)
  change ∀ p : P.ClosePin, P.close.pinBit (P.closeState X) p =
    P.close.pinBit (P.closeState X) (P.closeMate p)
  rintro ⟨i,j⟩
  cases i with
  | inl i =>
    change Fin (P.cell i).width at j
    change X i j = P.close.pinBit (P.closeState X) (P.closeMate (P.originalPin ⟨i,j⟩))
    rw [closeMate_original]
    cases h : P.outlet ⟨i,j⟩ with
    | none => exact hx.2 ⟨i,j⟩
    | some v =>
      change X i j = P.siteWord X v (P.pinNumber ⟨i,j⟩)
      rw [siteWord_pin,h,ite_eq_left (by rfl)]
      rfl
  | inr v =>
    change Fin (Fintype.card P.Pin) at j
    change P.siteWord X v j =
      P.close.pinBit (P.closeState X) (P.closeMate (P.sitePin v j))
    rw [closeMate_site]
    split
    · rename_i h
      rw [siteWord,ite_eq_left h]
      rfl
    · rfl

theorem unclose_site {Y : P.close.State} (hy : P.close.Valid Y) (v : Fin n) :
    Y (.inr v) = P.siteWord (P.unclose Y) v := by
  funext j
  change Fin (Fintype.card P.Pin) at j
  unfold siteWord
  split
  · rename_i h
    have eq : Y (.inr v) j = P.close.pinBit Y (P.closeMate (P.sitePin v j)) :=
      hy.2 (P.sitePin v j)
    exact eq.trans (congrArg (P.close.pinBit Y) ((P.closeMate_site v j).trans (ite_eq_left h)))
  · rename_i h
    have hx : Y (.inr v) ∈ twoWords (P.acceptsPin v) := hy.1 (.inr v)
    exact Bool.eq_false_iff.mpr fun hj => h (((two_iff _ _).mp hx).1 j hj)

/-- Every feasible closed state recovers all old coordinates with their
original labels. In particular closure introduces no choice of site bits. -/
theorem unclose_valid {Y : P.close.State} (hy : P.close.Valid Y) :
    P.Valid (P.unclose Y) ∧ (∀ i, P.load (P.unclose Y) i = 2) ∧
      P.closeState (P.unclose Y) = Y := by
  refine ⟨⟨fun i => hy.1 (.inl i),?_⟩,?_,?_⟩
  · intro p
    change P.pinBit (P.unclose Y) p = P.pinBit (P.unclose Y) (P.mate p)
    cases e : P.outlet p with
    | some v => rw [show P.mate p = p from P.free _ _ v e]
    | none =>
      have eq : P.close.pinBit Y (P.originalPin p) =
          P.close.pinBit Y (P.closeMate (P.originalPin p)) := hy.2 (P.originalPin p)
      rw [closeMate_original,e] at eq
      exact eq
  · intro v
    rw [← P.siteWord_valid,← P.unclose_site hy v]
    exact hy.1 (.inr v)
  · funext i
    change P.I ⊕ Fin n at i
    cases i with
    | inl i => rfl
    | inr v => exact (P.unclose_site hy v).symm

theorem close_optimal {X : P.State}
    (best : ∀ Y, P.Valid Y → (∀ i, P.load Y i = 2) → P.score Y ≤ P.score X) :
    ∀ Z, P.close.Valid Z → P.close.score Z ≤ P.close.score (P.closeState X) := by
  intro Z hz
  obtain ⟨valid,sat,_⟩ := P.unclose_valid hz
  rw [P.close_score,P.unclose_score]
  exact best _ valid sat

end TriangleFree.Wiring.Panel
