-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainTrackSites
public import TriangleFree.TurnMotion

@[expose] public section

namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring TurnPath
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {R : A.graph.TurnRule M} {x z : Transcript n A.edges}
    {U V : Finset (Fin n)} (p : BookPath A B r rep)
include p

theorem retained_track_same (P : ↥B.model.T) {D : Track 3 B.edges (A.edges + 2)}
    (data : D.PageData P.val (M ∘ rep.edge) (reported x ∘ rep.edge))
    (index : ∀ i, D.index i = Fin.castAdd 2 (rep.edge i))
    (turn : ∀ b, D.turn b = R.turns x ((triOrder P.val).u b) false)
    (hm : A.graph.Feasible M) (c : A.graph.Completed M U V x z) (ok : A.graph.Admissible M z)
    (sites : Separation.sites B.model.T (.inl P) ⊆ A.graph.centers M (reported x) U V) :
    ∀ i ∈ P.val.val, ∀ j ∈ P.val.val, ∀ v K,
      K ∈ A.graph.views M x v → R.pair K v (rep.edge i) (rep.edge j) →
        tag D.step i = tag D.step j := by
  intro i hi j hj v K hK pair
  obtain ⟨hit,ends,ne,_⟩ := R.valid _ _ _ _ pair
  rw [← p.coordinates.2.1 i] at ends
  rw [A.graph.view_report c.legal hK hit] at ne
  have inside : v ∈ Separation.sites B.model.T (.inl P) := by
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    simpa [eq_comm] using ends
  obtain ⟨b,rfl⟩ := ((triOrder P.val).sites_iff (P := P) v).mp inside
  apply D.tag_pair (v := b) (data.edges.symm ▸ hi) (data.edges.symm ▸ hj)
  · rw [data.left _ _ hi,data.right _ _ hi,ite_eq_left ends,ite_eq_left ends]
    exact ne
  rw [turn,index,index]
  exact R.keeps hm c ok (sites inside) hK pair

end TriangleFree.Forest.Stage.BookPath
