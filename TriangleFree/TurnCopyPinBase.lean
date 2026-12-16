-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCopy
public import TriangleFree.WireCloseState

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring
open scoped Classical
variable {n : ℕ} {A B : Stage n} {rep : A.model.Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (separated B.graph B.model.T B.model.w).State}
    (F : Copy A B rep D Z L Y)

/-- All positions of each terminal gate are copied, in order. -/
noncomputable def pin (p : (separated B.graph B.model.T B.model.w).Pin) : D.Pin :=
  ⟨F.gate p.1,Fin.cast (congrArg Cell.width (F.cell p.1)) p.2⟩

theorem pin_inj : Function.Injective F.pin := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  have ik : i = k := F.inj (congrArg Sigma.fst eq)
  subst k
  have jl : j = l := Fin.ext (congrArg (fun q : D.Pin => q.2.val) eq)
  subst l
  rfl

theorem pin_range (q : D.Pin) : q ∈ Set.range F.pin ↔ q.1 ∈ Set.range F.gate := by
  rcases q with ⟨i,j⟩
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p.1,congrArg Sigma.fst h⟩
  rintro ⟨k,h⟩
  change F.gate k = i at h
  subst i
  exact ⟨⟨k,Fin.cast (congrArg Cell.width (F.cell k)).symm j⟩,rfl⟩

theorem pin_loc (p : (separated B.graph B.model.T B.model.w).Pin) :
    D.outlet (F.pin p) = some ((separatedTile B.graph B.model.T B.model.w p.1).loc p.2) :=
  F.loc p.1 p.2

theorem pin_bit (p : (separated B.graph B.model.T B.model.w).Pin) :
    D.pinBit Z (F.pin p) = (separated B.graph B.model.T B.model.w).pinBit Y p :=
  F.state p.1 p.2

end TriangleFree.Forest.Stage.Assembly.Copy
