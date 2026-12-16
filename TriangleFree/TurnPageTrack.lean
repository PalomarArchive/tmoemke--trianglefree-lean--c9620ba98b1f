-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRetainTrackSame
public import TriangleFree.TurnEnds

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

include sites in
theorem page_see (v : Fin 3) : (triOrder P.val).u v ∈ A.graph.centers M (reported x) U V :=
  sites (((triOrder P.val).sites_iff (P := P) _).mpr ⟨v,rfl⟩)

include p c ok sites in
theorem page_end (R : A.graph.TurnRule M) (i : Fin B.edges) (hi : i ∈ P.val.val)
    (ne : M (rep.edge i) ≠ reported x (rep.edge i)) {t : ℤ} (unit : t = 1 ∨ t = -1) :
    ∃! a, R.signs x ((triOrder P.val).u a) false (Fin.castAdd 2 (rep.edge i)) = t := by
  apply R.one_end _ (triOrder P.val).vertex_injective c ok (page_see P sites) _ _ ne unit
  · rw [← p.coordinates.2.1,← (triOrder P.val).sites_iff (P := P)]
    exact mem_biUnion.mpr ⟨i,hi,by simp⟩
  rw [← p.coordinates.2.1,← (triOrder P.val).sites_iff (P := P)]
  exact mem_biUnion.mpr ⟨i,hi,by simp⟩

/-- This track is extracted from the three actual physical stars on
one restriction of the common record. It needs no global extension. -/
noncomputable def pageTrack (p : BookPath A B r rep) (P : ↥B.model.T) (R : A.graph.TurnRule M)
    (hm : A.graph.Feasible M) (c : A.graph.Completed M U V x z) (ok : A.graph.Admissible M z)
    (sites : Separation.sites B.model.T (.inl P) ⊆ A.graph.centers M (reported x) U V) :
    Track 3 B.edges (A.edges + 2) where
  edges := P.val.val
  index i := Fin.castAdd 2 (rep.edge i)
  inj _ _ e := p.coordinates.1 (Fin.castAdd_injective _ _ e)
  C := P.val.val.filter fun i => M (rep.edge i) ≠ reported x (rep.edge i)
  sub := filter_subset _ _
  X v := A.graph.slots (A.graph.double M) false ((triOrder P.val).u v)
  Y v := starSlots (answer x ((triOrder P.val).u v)) false
  z v := R.signs x ((triOrder P.val).u v) false
  turn v := R.turns x ((triOrder P.val).u v) false
  good v := (R.motion hm c ok (page_see P sites v) false).1
  changes v i hi h := mem_filter.mpr ⟨hi,((A.graph.star_changed (c.coherence ok) c.legal
    (answer_mem (c.queried (page_see P sites v))) M (rep.edge i)).mp h).2⟩
  pos i hi := p.page_end P c ok sites R i (mem_filter.mp hi).1 (mem_filter.mp hi).2 (.inl rfl)
  neg i hi := p.page_end P c ok sites R i (mem_filter.mp hi).1 (mem_filter.mp hi).2 (.inr rfl)

theorem page_data (R : A.graph.TurnRule M) :
    (p.pageTrack P R hm c ok sites).PageData P.val (M ∘ rep.edge) (reported x ∘ rep.edge) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro v i _
    rw [p.coordinates.2.1]
    exact A.graph.star_old M _ _
  intro v i _
  rw [p.coordinates.2.1]
  exact A.graph.star_new (c.coherence ok) c.legal
    (answer_mem (c.queried (page_see P sites v))) _

end TriangleFree.Forest.Stage.BookPath
