-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePanel
public import TriangleFree.SlotParity

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset
open scoped Classical
variable {n : ℕ} (P : Panel n)

/-- At each site the live coordinates correspond exactly to the open
pins incident to that site. Other positions are fixed to false. -/
noncomputable def pinNumber : P.Pin ≃ Fin (Fintype.card P.Pin) := Fintype.equivFin _

def outlet (p : P.Pin) : Option (Fin n) := P.loc p.1 p.2

noncomputable def acceptsPin (v : Fin n) (j : Fin (Fintype.card P.Pin)) : Prop :=
  P.outlet (P.pinNumber.symm j) = some v

noncomputable def closeCell : P.I ⊕ Fin n → Cell
  | .inl i => P.cell i
  | .inr v => ⟨_,twoWords (P.acceptsPin v),value 0,two_exchange (P.acceptsPin v) 0⟩

noncomputable abbrev ClosePin := Σ i, Fin (P.closeCell i).width

noncomputable def originalPin (p : P.Pin) : P.ClosePin := ⟨.inl p.1,p.2⟩

noncomputable def sitePin (v : Fin n) (j : Fin (Fintype.card P.Pin)) : P.ClosePin :=
  ⟨.inr v,j⟩

noncomputable def closeMate : P.ClosePin → P.ClosePin
  | ⟨.inl i,j⟩ =>
    match P.loc i j with
    | none => P.originalPin (P.mate ⟨i,j⟩)
    | some v => P.sitePin v (P.pinNumber ⟨i,j⟩)
  | ⟨.inr v,j⟩ =>
    if P.acceptsPin v j then P.originalPin (P.pinNumber.symm j) else P.sitePin v j

theorem closeMate_original (p : P.Pin) :
    P.closeMate (P.originalPin p) =
      match P.outlet p with
      | none => P.originalPin (P.mate p)
      | some v => P.sitePin v (P.pinNumber p) := by
  cases p
  rfl

theorem closeMate_site (v : Fin n) (j : Fin (Fintype.card P.Pin)) :
    P.closeMate (P.sitePin v j) =
      if P.acceptsPin v j then P.originalPin (P.pinNumber.symm j) else P.sitePin v j := by
  rfl

theorem mate_outlet (p : P.Pin) : P.outlet (P.mate p) = P.outlet p := by
  cases e : P.outlet p with
  | some v =>
    rw [P.free p.1 p.2 v e]
    exact e
  | none =>
    cases f : P.outlet (P.mate p) with
    | none => rfl
    | some v =>
      have same : P.mate (P.mate p) = P.mate p := P.free _ _ v f
      rw [P.inv] at same
      rw [← same,e] at f
      contradiction

theorem closeMate_involutive : Function.Involutive P.closeMate := by
  rintro ⟨i,j⟩
  cases i with
  | inl i =>
    change P.closeMate (P.closeMate (P.originalPin ⟨i,j⟩)) = P.originalPin ⟨i,j⟩
    rw [closeMate_original]
    cases e : P.outlet ⟨i,j⟩ with
    | none => simp [closeMate_original,P.mate_outlet,e,P.inv _]
    | some v => simp [closeMate_site,acceptsPin,e]
  | inr v =>
    change Fin (Fintype.card P.Pin) at j
    change P.closeMate (P.closeMate (P.sitePin v j)) = P.sitePin v j
    rw [closeMate_site]
    split
    · rename_i h
      rw [closeMate_original,show P.outlet _ = _ from h]
      simp
    · rw [closeMate_site,ite_eq_right (by assumption)]

noncomputable def close : Panel n where
  I := P.I ⊕ Fin n
  cell := P.closeCell
  mate := P.closeMate
  inv := P.closeMate_involutive
  loc _ _ := none
  free := by simp

theorem close_nonempty (h : 0 < n) : Nonempty P.close.I := ⟨Sum.inr ⟨0,h⟩⟩

theorem close_internal (p : P.close.Pin) : P.close.loc p.1 p.2 = none := rfl

end TriangleFree.Wiring.Panel
