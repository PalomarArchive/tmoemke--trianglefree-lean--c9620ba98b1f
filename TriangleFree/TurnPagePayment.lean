-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPageTrack
public import TriangleFree.TurnSlots

@[expose] public section

namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring TurnPath Query
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {R : A.graph.TurnRule M} {x y z : Transcript n A.edges}
    {U V : Finset (Fin n)} (p : BookPath A B r rep)
variable (P : ↥B.model.T) (hm : A.graph.Feasible M)
    (c : A.graph.Completed M U V x z) (ok : A.graph.Admissible M z)
    (sites : Separation.sites B.model.T (.inl P) ⊆ A.graph.centers M (reported x) U V)
variable {Y : (separated B.graph B.model.T B.model.w).State}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (prot : R.Protects (B.model.T.image rep.page))

def pageGroup (rep : A.model.Replacement B.model) (P : ↥B.model.T) :=
  P.val.val.image fun i => Fin.castAdd 2 (rep.edge i)

/-- Positive on the physical side. No completed record, witness of
orientation, or choice of trails is needed as an argument. -/
noncomputable def pageIncidence (rep : A.model.Replacement B.model)
    (P : ↥B.model.T) (R : A.graph.TurnRule M)
    (Y : (separated B.graph B.model.T B.model.w).State) (x : Transcript n A.edges) (j : Fin 6) : ℚ :=
  R.slot x ((triOrder P.val).u (pagePair j).1) (pageGroup rep P)
    (pageSplit (Y (.inl P)) (pagePair j).1) (pagePair j).2

include c ok sites in
theorem page_incidence_joint {U' V' : Finset (Fin n)} (j : Fin 6)
    (other : A.graph.Completed M U' V' y z)
    (hit : (triOrder P.val).u (pagePair j).1 ∈ A.graph.centers M (reported y) U' V') :
    pageIncidence rep P R Y x j = pageIncidence rep P R Y y j := by
  rw [pageIncidence,pageIncidence,R.slot_joint ok c other (page_see P sites _) hit]

include ref in
theorem page_slots (R : A.graph.TurnRule M) :
    let D := p.pageTrack P R hm c ok sites
    ∃ Z : D.Places (pageSplit (Y (.inl P))), ∀ j,
      pageIncidence rep P R Y x j = (Z (pagePair j).1).signal (D.z (pagePair j).1) (pagePair j).2 := by
  let D := p.pageTrack P R hm c ok sites
  have labs : D.Labels (pageSplit (Y (.inl P))) :=
    p.retained_labels P ref (p.page_data P hm c ok sites R)
  choose Z eq using fun b => LocalTurn.slot_witness (D.good b) (labs b)
  exact ⟨Z,fun j => congrFun (eq (pagePair j).1) (pagePair j).2⟩

include p hm c ok sites ref prot in
/-- Gate-side signs from a fixed function of the completed chart pay
the exact credit. Each of the six opposite physical signs can be read
independently on any other chart that sees its center. -/
theorem page_payment :
    ∃ (f g : Fin B.edges → Fin 6) (I : Finset (Fin B.edges)),
      (∀ j, -pageIncidence rep P R Y x j = (Trails.net f g I {j} : ℚ)) ∧
      Trails.Pays f g I (pageTile B.graph B.model.w P.val).cell.S (Y (.inl P))
        (pageTile B.graph B.model.w P.val).cell.F
        (∑ e, Separation.coeff B.model.T rep.edge A.model.w (.inl P) e *
          (bit (reported x e) - bit (M e))) := by
  have data := p.page_data P hm c ok sites R
  have same := p.retained_track_same (R := R) P data (fun _ => rfl) (fun _ => rfl)
    hm c ok sites
  obtain ⟨Z,eq⟩ := p.page_slots P hm c ok sites ref R
  obtain ⟨f,g,I,net,pays⟩ := p.retained_track_pay P ref data prot c.legal c.feasible same Z
  exact ⟨f,g,I,fun j => by rw [eq j]; exact net j,pays⟩

end TriangleFree.Forest.Stage.BookPath
