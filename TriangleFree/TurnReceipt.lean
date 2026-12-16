-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCopy
public import TriangleFree.TurnTerminal
public import TriangleFree.TurnAuxRoute

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring BookPath Panel Panel.Routing
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {x y z : Transcript n A.edges}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (terminal B).State} (F : Assembly.Copy A B rep D Z L Y)
    (R : A.graph.TurnRule M)

theorem receipt_cast {C E : Cell} {X : Word C.width} {W : Word E.width}
    {u : Vec C.width} {a : Vec E.width} {d : ℚ} (eq : C = E)
    (bits : ∀ j, W (Fin.cast (congrArg Cell.width eq) j) = X j)
    (sig : ∀ j, a (Fin.cast (congrArg Cell.width eq) j) = u j)
    (pay : Receipt C X u d) : Receipt E W a d := by
  subst E
  have wx : W = X := funext bits
  have au : a = u := funext sig
  rwa [wx,au]

variable (p : BookPath A B r rep) (hm : A.graph.Feasible M)
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (prot : R.Protects (B.model.T.image rep.page))

include p hm ref prot in
theorem copy_receipt (i : Separation.Index B.model.T)
    (c : A.graph.Completed M (L.B (F.gate i)) (L.C (F.gate i)) x z)
    (ok : A.graph.Admissible M z) (u : Vec (D.cell (F.gate i)).width)
    (sig : ∀ j, u (Fin.cast (congrArg Cell.width (F.cell i)) j) =
      -BookPath.incidence rep R Y x i j) :
    Receipt (D.cell (F.gate i)) (Z (F.gate i)) u
      (∑ e, L.coeff (F.gate i) e * (bit (reported x e) - bit (M e))) := by
  rw [F.coeff]
  have sites : Separation.sites B.model.T i ⊆
      A.graph.centers M (reported x) (L.B (F.gate i)) (L.C (F.gate i)) := by
    rw [F.sites,centers]
    exact fun _ h => mem_union_left _ (mem_union_right _ h)
  exact receipt_cast (F.cell i) (F.state i) sig (p.terminal_receipt ref prot hm i c ok sites)

/-- Local validity and flow at an original gate follow from the
same receipts if that gate reads its own pins. -/
theorem first_checked (Q : D.Routing A.graph) (i : D.I)
    (own : ∀ j, Q.source ⟨i,j⟩ = i)
    (works : ∀ x z, A.graph.Completed M (L.B i) (L.C i) x z → A.graph.Admissible M z →
      Receipt (D.cell i) (Z i) (fun j => Q.signal x ⟨first A.graph i,j⟩) (Q.charge L M i x)) :
    (Q.charts L M).Local (D.reference A.graph M Z) (first A.graph i) ∧
      (Q.charts L M).Flow (first A.graph i) := by
  have same (j) : Q.reader ⟨first A.graph i,j⟩ = first A.graph i :=
    congrArg (first A.graph) (own j)
  constructor
  · apply Charts.Local.trails same
    rintro x ⟨z,ok,c⟩
    exact works x z c ok
  apply Charts.flow_of_trails _ same
  rintro x ⟨z,ok,c⟩
  obtain ⟨k,I,f,g,h,_⟩ := works x z c ok
  exact ⟨k,I,f,g,h⟩

end TriangleFree.Forest.Stage.Assembly.Copy
