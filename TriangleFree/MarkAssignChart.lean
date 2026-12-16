-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkAssignWord
public import TriangleFree.WireTreePoint
public import TriangleFree.TurnNet

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    (P : Model H β) (T : Finset (Fin n)) {M : Word k}
    {x y z : Transcript n k} {edge : Fin m → Fin k} {K : H.Page}
    {v : Fin n} {U V : Finset (Fin n)} {W : TurnKey n k}

/-- The fixed thin choice needs only reported words. The survey of
the three stars on a page gives exactly the same allowable partners. -/
theorem wordChoice_chart (same : ∀ i, H.edge i = G.edge (edge i)) (M : Word k)
    (ok : G.starOK x) :
    P.wordChoice T (reported x ∘ edge) = P.thinChoice T G edge M x := by
  funext K
  let D := fun v : ↥K.sites => G.localStars M v.val x
  have eq : P.freeChoice T (K.survey edge D) K = P.freeChoice T (reported x ∘ edge) K :=
    funext fun e => propext (P.survey_freeChoice T same M ok e)
  have pick : proposed G M (P.thinRule T edge) x K =
      P.wordChoice T (reported x ∘ edge) K :=
    congrArg (fun A => pickFree A (P.anchor T K)) eq
  unfold thinChoice pageChoice
  dsimp only
  rw [pick]
  split
  · rfl
  next miss =>
    by_cases h : ∃ e, P.freeChoice T (reported x ∘ edge) K e
    · have good : P.freeChoice T (reported x ∘ edge) K
          (P.wordChoice T (reported x ∘ edge) K) := by
        rw [wordChoice,pickFree,dite_eq_left h]
        exact h.choose_spec
      exact (miss ⟨good.1,good.2.1⟩).elim
    rw [wordChoice,pickFree,dite_eq_right h]

/-- Every incident color at a site of the copied page survives taking
the component excerpt, even if the other endpoint is not queried there. -/
theorem view_link (same : ∀ i, H.edge i = G.edge (edge i))
    (read : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V) (hW : W ∈ G.views M x v)
    (inside : ∀ i ∈ K.val, edge i ∈ W.1)
    {i j : Fin n} {e : Fin m} (hi : i ∈ K.sites) (link : H.Links e i j) :
    (reported W.2 ∘ edge) e = (reported x ∘ edge) e := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hW
  obtain ⟨d,hd,pos⟩ := mem_biUnion.mp hi
  obtain ⟨_,B,re,hu,hw⟩ := (mem_filter.mp (inside d hd)).2
  rw [← same] at hu hw
  have seen : i ∈ Visible.component (G.unionAdj M (reported x)) A := by
    simp only [mem_insert,mem_singleton] at pos
    rcases pos with rfl|rfl
    · exact re.sub hu
    exact re.sub hw
  have done := read.closed i (G.in_region hv
    (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨A,hA,seen⟩))))
  have inner : innerQuery (G.excerpt M A x) i :=
    ⟨_,mem_filter.mpr ⟨answer_mem done,seen⟩⟩
  have new : G.Links (edge e) i j := by
    unfold Links at link ⊢
    rwa [← same]
  simpa only [new.paint,view,excerpt,Function.comp_apply] using G.reported_paint_stable i (filter_subset _ x)
    (read.coherence ok) read.legal inner j

end TriangleFree.Forest.Model
