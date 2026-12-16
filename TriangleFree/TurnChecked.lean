-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnReducedPair
public import TriangleFree.TurnCombine
public import TriangleFree.TurnAuxChecked
public import TriangleFree.TurnStop

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring BookPath Panel Panel.Routing
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {x y z : Transcript n A.edges}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (terminal B).State} (F : Assembly.Copy A B rep D Z L Y)
    (R : A.graph.TurnRule M)
variable (b : Books D A.edges)


/-- All contributions outside the removed books are discharged,
including their interaction with the physical balances. -/
theorem install_checked (p : BookPath A B r rep) (hm : A.graph.Feasible M)
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (prot : R.Protects (B.model.T.image rep.page)) (h : F.Reduced R b) :
    (F.install R b).Checked L M Z := by
  have gates := F.reduced_gates R b h p hm ref prot
  exact R.extended_checked D (F.readAt b) (F.moveAt b) (F.atGate R b) (F.atStar R b) L Z hm
    (F.reduced_pair R b h) (F.reduced_reverse R b h)
    (F.open_stars p ref hm (F.at_star R b) (F.reduced_stars R b h))
    (fun i => (gates i).1) (fun i => (gates i).2)

theorem separated_checked (A : Stage n) (hv : A.Valued) (ready : A.model.Ready)
    (sep : A.Separated) {M : Word A.edges} (hm : A.graph.Feasible M)
    (Y : (terminal A).State)
    (ref : Tile.Represents (separatedTile A.graph A.model.T A.model.w) M Y) :
    ∃ Q : (terminal A).Routing A.graph, Q.Checked (Layout.last _ _ _ sep) M Y := by
  have path := BookPath.stop A hv ready sep
  obtain ⟨R,prot⟩ := path.retained_turns hm
  obtain ⟨F,b,h⟩ := stop_reduced A sep Y R
  exact ⟨_,F.install_checked R b path hm ref prot h⟩

end TriangleFree.Forest.Stage.Assembly.Copy
