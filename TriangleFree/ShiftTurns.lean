-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftTurnsCancel

@[expose] public section

/-! A minimum partition into packets with at most two free incidences
respects every prescribed turn, simultaneously at all vertices. -/
namespace TriangleFree.Graph.Guard
open Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {X Y : Word m} {E : Finset (Fin m)}
  {R : Fin n → Fin m → Fin m → Prop} {U V : Finset (Fin m)} {B : Finset (Finset (Fin m))}

structure Parts (G : Graph n m) (E : Finset (Fin m)) (R : Fin n → Fin m → Fin m → Prop)
    (B : Finset (Finset (Fin m))) : Prop where
  cover : B.biUnion id = E
  separate : Set.PairwiseDisjoint (B : Set (Finset (Fin m))) id
  bound : ∀ U ∈ B, charge G R U ≤ 2

theorem start (G : Graph n m) (E : Finset (Fin m)) (R : Fin n → Fin m → Fin m → Prop) :
    Parts G E R (E.image fun e => {e}) := by
  constructor
  · ext e
    simp
  · intro U hu V hv ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have neq : i ≠ j := by rintro rfl; exact ne rfl
    exact Finset.disjoint_singleton.mpr neq
  · intro U hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact single G R i

theorem Parts.coarsen (p : Parts G E R B) (hU : U ∈ B) (hV : V ∈ B)
    (ne : U ≠ V) (pay : charge G R (U ∪ V) ≤ 2) :
    ∃ C, Parts G E R C ∧ C.card < B.card := by
  let D := (B.erase U).erase V
  have sm : D.card + 1 < B.card := by
    have a := card_erase_add_one hU
    have b := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hV⟩ : V ∈ B.erase U)
    unfold D
    omega
  have dis (X : Finset (Fin m)) (h : X ∈ D) : Disjoint (U ∪ V) X := by
    obtain ⟨xv,x⟩ := mem_erase.mp h
    obtain ⟨xu,hx⟩ := mem_erase.mp x
    exact disjoint_union_left.mpr ⟨p.separate hU hx xu.symm,p.separate hV hx xv.symm⟩
  have sub : D ⊆ B := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  refine ⟨insert (U ∪ V) D, ⟨?_,?_,?_⟩,(card_insert_le _ _).trans_lt sm⟩
  · rw [← p.cover]
    apply Subset.antisymm
    · intro a ha
      obtain ⟨X,hx,ax⟩ := mem_biUnion.mp ha
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_union.mp ax with z | z
        · exact mem_biUnion.mpr ⟨U,hU,z⟩
        · exact mem_biUnion.mpr ⟨V,hV,z⟩
      · exact mem_biUnion.mpr ⟨X,sub hx,ax⟩
    · intro a ha
      obtain ⟨X,hx,ax⟩ := mem_biUnion.mp ha
      by_cases u : X = U
      · subst X
        exact mem_biUnion.mpr ⟨_,mem_insert_self _ _,mem_union_left _ ax⟩
      by_cases v : X = V
      · subst X
        exact mem_biUnion.mpr ⟨_,mem_insert_self _ _,mem_union_right _ ax⟩
      exact mem_biUnion.mpr ⟨X,mem_insert_of_mem (mem_erase.mpr
        ⟨v,mem_erase.mpr ⟨u,hx⟩⟩),ax⟩
  · intro X hx Y hy diff
    rcases mem_insert.mp hx with x | x <;> rcases mem_insert.mp hy with y | y
    · exact (diff (x.trans y.symm)).elim
    · subst X; exact dis _ y
    · subst Y; exact (dis _ x).symm
    · exact p.separate (sub x) (sub y) diff
  · intro X hx
    rcases mem_insert.mp hx with rfl | h
    · exact pay
    · exact p.bound X (sub h)

theorem partition (h : G.Guard X Y E R) :
    ∃ B : Finset (Finset (Fin m)), B.biUnion id = E ∧
      Set.PairwiseDisjoint (B : Set (Finset (Fin m))) id ∧
      (∀ U ∈ B, Forest.Step (∑ e ∈ U, G.edgeShift X Y e)) ∧
      ∀ v e f, R v e f → ∀ U ∈ B, (e ∈ U ↔ f ∈ U) := by
  let choices := univ.filter (Parts G E R)
  have ex : choices.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_univ _,start G E R⟩⟩
  obtain ⟨B,hB,least⟩ := choices.exists_min_image card ex
  have p := (mem_filter.mp hB).2
  have stay (v e f) (r : R v e f) (U) (hu : U ∈ B) (he : e ∈ U) : f ∈ U := by
    have fe := (h.turn _ _ _ r).2.1
    rw [← p.cover] at fe
    obtain ⟨V,hv,hf⟩ := mem_biUnion.mp fe
    by_cases ne : U = V
    · subst V; exact hf
    have pay := h.merge (show Disjoint U V from p.separate hu hv ne) he hf r
      (p.bound _ hu) (p.bound _ hv)
    obtain ⟨C,hC,lt⟩ := p.coarsen hu hv ne pay
    exact (lt.not_ge (least C (mem_filter.mpr ⟨mem_univ _,hC⟩))).elim
  exact ⟨B,p.cover,p.separate,fun U hu => h.short (p.bound U hu),
    fun v e f r U hu => ⟨stay _ _ _ r U hu,stay _ _ _ ((h.pairs v).swap r) U hu⟩⟩

end TriangleFree.Graph.Guard
