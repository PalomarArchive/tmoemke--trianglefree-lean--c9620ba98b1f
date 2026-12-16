-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainTrackLoad
public import TriangleFree.TurnTrackPorts
public import TriangleFree.TurnPathPorts

@[expose] public section

namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring TurnPath
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {R : A.graph.TurnRule M} {x : Transcript n A.edges}
    (p : BookPath A B r rep)
include p

/-- At every retained triangle any placement on the three stars pays
the assigned change in original edge weights. Its trail ends realize
the negatives of the six physical signals, in gate coordinates. -/
theorem retained_track_pay (P : ↥B.model.T)
    {Y : (separated B.graph B.model.T B.model.w).State}
    {D : Track 3 B.edges (A.edges + 2)}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (data : D.PageData P.val (M ∘ rep.edge) (reported x ∘ rep.edge))
    (prot : R.Protects (B.model.T.image rep.page))
    (ok : A.graph.starOK x) (feas : A.graph.Feasible (reported x))
    (same : ∀ i ∈ P.val.val, ∀ j ∈ P.val.val, ∀ v K,
      K ∈ A.graph.views M x v → R.pair K v (rep.edge i) (rep.edge j) →
        tag D.step i = tag D.step j)
    (P' : D.Places (pageSplit (Y (.inl P)))) :
    ∃ (f g : Fin B.edges → Fin 6) (I : Finset (Fin B.edges)),
      (∀ j, -(P' (pagePair j).1).signal (D.z (pagePair j).1) (pagePair j).2 =
        (Trails.net f g I {j} : ℚ)) ∧
      Trails.Pays f g I (pageTile B.graph B.model.w P.val).cell.S (Y (.inl P))
        (pageTile B.graph B.model.w P.val).cell.F
        (∑ e, Separation.coeff B.model.T rep.edge A.model.w (.inl P) e *
          (bit (reported x e) - bit (M e))) := by
  let W : Word 6 := Y (.inl P)
  have hk : 0 < B.edges := Fin.pos ((triOrder P.val).e 0)
  have ports := D.port_data P' hk pagePair
  have eq : (fun j => pageSplit W (pagePair j).1 (pagePair j).2) = W := by
    funext j
    simp [pageSplit]
  rw [eq] at ports
  obtain ⟨f,g,ends,net⟩ := ports.ports (by decide) D.partial_step D.stable
  refine ⟨f,g,D.C.image (tag D.step),net,?_⟩
  have cover (i) (hi : i ∈ P.val.val) (ne : M (rep.edge i) ≠ reported x (rep.edge i)) :
      tag D.step i ∈ D.C.image (tag D.step) := by
    apply mem_image_of_mem
    rw [data.changes]
    exact mem_filter.mpr ⟨hi,ne⟩
  exact p.retained_pay P ref prot ok feas same cover
    (fun h _ => data.load P' hk (p.retained_labels P ref data) {h}) ends

end TriangleFree.Forest.Stage.BookPath
