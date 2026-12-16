-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointRoute
public import TriangleFree.JointCancel
public import TriangleFree.SpanHub

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

namespace BookGates
open Stage.Assembly.Copy
variable (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (move : J.panel.I → J.panel.I → Transcript n k → ℚ)

/-- Use the first paid slot as a common reader for the original
incidences at this vertex. Only the terms for chords at their center
are sent directly from one book port to another. -/
noncomputable def matrix (i : ↥T) (x : Transcript n k) : Fin (m+2) → Fin (m+2) → ℚ :=
  Fin.append
    (fun e => Fin.append (fun f => if e ∈ P.treeEdges T ∧ f ∈ P.treeEdges T
      then -P.through T ι R x i.val e f else 0)
      (fun j => if e ∈ P.treeEdges T ∧ j = 0 then P.starPart T ι R x i.val e else 0))
    (fun j => Fin.append
      (fun e => if e ∈ P.treeEdges T ∧ j = 0 then -P.starPart T ι R x i.val e else 0)
      (fun l => if j = l then 0 else if j = 0 then J.hubSlot ι R Z x i 1 else -J.hubSlot ι R Z x i 1))

theorem matrix_tree (l : P.Laws) (i : ↥T) (e : Fin m) (x : Transcript n k) :
    J.hubSignal ι R Z x i (Fin.castAdd 2 e) = ∑ t, J.matrix ι R Z i x (Fin.castAdd 2 e) t := by
  rw [Fin.sum_univ_add]
  simp only [matrix,Fin.append_left,Fin.append_right]
  by_cases he : e ∈ P.treeEdges T
  · rw [J.hub_left ι R Z x ⟨e,he⟩ i,J.tree_left ι R Z x ⟨e,he⟩ i.val i.property,hubTerm_split l he]
    simp only [he,true_and,sum_ite_eq',mem_univ,↓reduceIte,sum_ite_mem,univ_inter,
      sum_neg_distrib,sub_eq_neg_add]
  simp [hubSignal,he]

variable {J ι Z}
namespace Reads
variable (read : J.Reads (M ∘ ι) Z)
variable (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (same : ∀ t, H.edge t = G.edge (ι t))

variable (hm : G.Feasible M)
include read same hm D l ev in
theorem matrix_slot (i : ↥T) (j : Fin 2)
    (c : G.Completed M (P.bookSites T (.inr i)) ∅ x z) (ok : G.Admissible M z) :
    J.hubSignal ι R Z x i (Fin.natAdd m j) = ∑ t, J.matrix ι R Z i x (Fin.natAdd m j) t := by
  have hv : i.val ∈ G.centers M (reported x) (P.bookSites T (.inr i)) ∅ :=
    mem_union_left _ (mem_union_left _ (mem_singleton_self _))
  have inj : Function.Injective ι := fun f g h => H.simple (by rw [same,same,h])
  have eq := read.hubSlot_total (v := i) R inj same hm c ok hv
  rw [← D.star_sum l ev same c ok i.property hv,Fin.sum_univ_two] at eq
  rw [Fin.sum_univ_add,hub_right]
  simp only [matrix,Fin.append_right,Fin.append_left,Fin.sum_univ_two]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · simp only [and_true,↓reduceIte,sum_ite_mem,univ_inter,sum_neg_distrib,zero_ne_one,
      zero_add]
    linarith only [eq]
  simp

end Reads
end BookGates

end TriangleFree.Forest.Model
