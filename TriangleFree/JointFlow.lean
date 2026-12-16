-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointMatrix

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

theorem starPart_same (ok : G.Admissible M z) (he : e ∈ P.treeEdges T)
    (left : G.Completed M (P.bookSites T (.inl ⟨e,he⟩)) ∅ x z)
    (right : G.Completed M {i} ∅ y z) :
    P.starPart T ι R x i e = P.starPart T ι R y i e := by
  by_cases hit : (H.edge e).1 = i ∨ (H.edge e).2 = i
  · have hl : i ∈ G.centers M (reported x) (P.bookSites T (.inl ⟨e,he⟩)) ∅ := by
      apply mem_union_left _ (mem_union_left _ ?_)
      exact mem_insert.mpr (hit.imp Eq.symm fun t => mem_singleton.mpr t.symm)
    have hr : i ∈ G.centers M (reported y) {i} ∅ :=
      mem_union_left _ (mem_union_left _ (mem_singleton_self _))
    rw [starPart,starPart,R.signs_same left ok hl,R.signs_same right ok hr]
  simp [starPart,jointCount,countAt,hit]

namespace BookGates
open Stage.Assembly.Copy
variable (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (move : J.panel.I → J.panel.I → Transcript n k → ℚ)

theorem matrix_reverse (l : P.Laws) (same : ∀ t, H.edge t = G.edge (ι t))
    (ok : G.Admissible M z) (i : ↥T) (p q : Fin (m+2))
    (left : G.Completed M (P.bookSites T (J.hubRead i p)) ∅ x z)
    (right : G.Completed M (P.bookSites T (J.hubRead i q)) ∅ y z) :
    J.matrix ι R Z i x p q = -J.matrix ι R Z i y q p := by
  revert left right
  refine Fin.addCases ?_ ?_ p
  · intro e
    refine Fin.addCases ?_ ?_ q
    · intro f a b
      simp only [matrix,Fin.append_left]
      by_cases good : e ∈ P.treeEdges T ∧ f ∈ P.treeEdges T
      · rw [J.hubRead_left ⟨e,good.1⟩] at a
        rw [J.hubRead_left ⟨f,good.2⟩] at b
        rw [ite_eq_left good,ite_eq_left good.symm,through_reverse l same ok good.1 good.2 a b]
      simp only [ite_eq_right good,ite_eq_right (mt And.symm good),neg_zero]
    intro j a b
    simp only [matrix,Fin.append_left,Fin.append_right]
    by_cases good : e ∈ P.treeEdges T ∧ j = 0
    · rw [J.hubRead_left ⟨e,good.1⟩] at a
      rw [J.hubRead_right] at b
      rw [ite_eq_left good,ite_eq_left good,neg_neg,starPart_same ok good.1 a b]
    rw [ite_eq_right good,ite_eq_right good,neg_zero]
  intro j
  refine Fin.addCases ?_ ?_ q
  · intro e a b
    simp only [matrix,Fin.append_left,Fin.append_right]
    by_cases good : e ∈ P.treeEdges T ∧ j = 0
    · rw [J.hubRead_left ⟨e,good.1⟩] at b
      rw [J.hubRead_right] at a
      rw [ite_eq_left good,ite_eq_left good,starPart_same ok good.1 b a]
    rw [ite_eq_right good,ite_eq_right good,neg_zero]
  intro k a b
  rw [J.hubRead_right] at a b
  rw [a.restriction.trans b.restriction.symm]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp [matrix]

variable {J ι Z}
namespace Reads
variable (read : J.Reads (M ∘ ι) Z)
variable (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (same : ∀ t, H.edge t = G.edge (ι t))

variable (hm : G.Feasible M)
include read same hm in
theorem route_current (i : ↥T) :
    (J.routing ι R Z move).Current G M (J.layout D l ev) (.inr i) := by
  refine ⟨fun p q x => J.matrix ι R Z i x p q,?_,?_⟩
  · intro z ok p x
    change G.Completed M (P.bookSites T (J.hubRead i p)) ∅ x z →
      J.hubSignal ι R Z x i p = ∑ q, J.matrix ι R Z i x p q
    refine Fin.addCases ?_ ?_ (p : Fin (m+2))
    · exact fun e _ => J.matrix_tree ι R Z l i e x
    intro j c
    rw [J.hubRead_right] at c
    exact read.matrix_slot R D l ev same hm i j c ok
  intro z ok p q x y a b
  exact J.matrix_reverse ι R Z l same ok i p q a b

end Reads
end BookGates

end TriangleFree.Forest.Model
