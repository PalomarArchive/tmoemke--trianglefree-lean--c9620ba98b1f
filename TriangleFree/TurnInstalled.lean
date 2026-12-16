-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnInstall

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
variable (p : BookPath A B r rep) (hm : A.graph.Feasible M)
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (prot : R.Protects (B.model.T.image rep.page))

def GateOK (D : Panel n) (L : D.Layout A.graph A.model.w)
    (M : Word A.edges) (Z : D.State) (Q : D.Routing A.graph) (i : D.I) : Prop :=
  (Q.charts L M).Local (D.reference A.graph M Z) (first A.graph i) ∧
  (Q.charts L M).Flow (first A.graph i)

include p hm ref prot in
theorem installed_gate (i : Separation.Index B.model.T) :
    GateOK (A := A) D L M Z (F.install R b) (F.gate i) := by
  apply first_checked (F.install R b) (F.gate i) (F.own b i)
  intro x z c ok
  rw [F.bill]
  exact F.copy_receipt R p hm ref prot i c ok _ (fun j => F.at_gate R b i j x)

/-- Every copied pin is an external pin. Its negative can be read on
the actual physical chart at its own location. -/
theorem installed_pair (q : D.Pin) (inside : q.1 ∈ Set.range F.gate) :
    ∃ v, D.outlet q = some v ∧
      ∀ z, A.graph.Admissible M z → ∀ x y,
        A.graph.Completed M (L.B (F.readAt b q)) (L.C (F.readAt b q)) x z →
        A.graph.Completed M ∅ {v} y z →
        F.atStar R b y q = -F.atGate R b x q := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (F.pin_range q).mpr inside
  change Separation.Index B.model.T at i
  change Fin ((terminal B).cell i).width at j
  let v := (separatedTile B.graph B.model.T B.model.w i).loc j
  refine ⟨v,F.pin_loc _,?_⟩
  intro z ok x y c other
  have own : F.readAt b (F.pin ⟨i,j⟩) = F.gate i := F.own b i _
  rw [own,F.sites] at c
  rw [F.at_star,F.at_gate,neg_neg]
  exact (terminal_joint (rep := rep) (R := R) (Y := Y) i c ok
    (fun _ h => mem_union_left _ (mem_union_right _ h)) j other
    (mem_union_left _ (mem_union_right _ (mem_singleton_self v)))).symm

end TriangleFree.Forest.Stage.Assembly.Copy
