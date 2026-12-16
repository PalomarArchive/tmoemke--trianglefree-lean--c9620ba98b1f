-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnReceipt
public import TriangleFree.TurnCopyPinBase
public import TriangleFree.TurnAuxPair

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring BookPath Panel Panel.Routing
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {x y z : Transcript n A.edges}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (terminal B).State} (F : Assembly.Copy A B rep D Z L Y)
    (R : A.graph.TurnRule M)

/-- Input functions on the original panel. Only the values on book
gates are used. Values at every surviving gate will be overwritten. -/
structure Books (D : Panel n) (m : ℕ) where
  read : D.Pin → D.I
  move : D.I → D.I → Transcript n m → ℚ
  gateSignal : Transcript n m → D.Pin → ℚ
  starSignal : Transcript n m → D.Pin → ℚ

variable (b : Books D A.edges)

noncomputable def readAt (q : D.Pin) : D.I :=
  if q.1 ∈ Set.range F.gate then q.1 else b.read q

noncomputable def moveAt (i j : D.I) : Transcript n A.edges → ℚ :=
  if i ∈ Set.range F.gate ∨ j ∈ Set.range F.gate then 0 else b.move i j

noncomputable def atStar (x : Transcript n A.edges) : D.Pin → ℚ :=
  Function.extend F.pin (fun q => BookPath.incidence rep R Y x q.1 q.2) (b.starSignal x)

noncomputable def atGate (x : Transcript n A.edges) : D.Pin → ℚ :=
  Function.extend F.pin (fun q => -BookPath.incidence rep R Y x q.1 q.2) (b.gateSignal x)

noncomputable def install : D.Routing A.graph :=
  R.extendRouting D (F.readAt b) (F.moveAt b) (F.atGate R b) (F.atStar R b)

theorem at_star (i : Separation.Index B.model.T) (j : Fin ((terminal B).cell i).width)
    (x : Transcript n A.edges) :
    F.atStar R b x (F.pin ⟨i,j⟩) = BookPath.incidence rep R Y x i j :=
  F.pin_inj.extend_apply _ _ _

theorem at_gate (i : Separation.Index B.model.T) (j : Fin ((terminal B).cell i).width)
    (x : Transcript n A.edges) :
    F.atGate R b x (F.pin ⟨i,j⟩) = -BookPath.incidence rep R Y x i j :=
  F.pin_inj.extend_apply _ _ _

theorem at_book (q : D.Pin) (book : q.1 ∉ Set.range F.gate) (x : Transcript n A.edges) :
    F.readAt b q = b.read q ∧ F.atGate R b x q = b.gateSignal x q ∧
      F.atStar R b x q = b.starSignal x q := by
  have out := mt (F.pin_range q).mp book
  exact ⟨ite_eq_right book,Function.extend_apply' _ _ _ out,Function.extend_apply' _ _ _ out⟩

theorem own (i : Separation.Index B.model.T) (j : Fin (D.cell (F.gate i)).width) :
    F.readAt b ⟨F.gate i,j⟩ = F.gate i :=
  ite_eq_left (Set.mem_range_self i)

theorem bill (i : Separation.Index B.model.T) (x : Transcript n A.edges) :
    (F.install R b).charge L M (F.gate i) x =
      ∑ e, L.coeff (F.gate i) e * (bit (reported x e) - bit (M e)) := by
  have zero (j : D.I) : (F.install R b).send (F.gate i) j x = 0 :=
    congrFun (show F.moveAt b (F.gate i) j = 0 from
      ite_eq_left (Or.inl (Set.mem_range_self i))) x
  rw [Routing.charge,sum_eq_zero (fun j _ => zero j),add_zero]

end TriangleFree.Forest.Stage.Assembly.Copy
