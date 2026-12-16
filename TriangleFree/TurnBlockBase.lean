-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPhysicalSlots
public import TriangleFree.TurnPagePayment
public import TriangleFree.TurnSingle

@[expose] public section

/-! Initial labels for an individual physical reader. Computing them
uses only the reference state, including at a terminal page. -/
namespace TriangleFree.Forest.Stage.BookPath
open Graph Finset Wiring TurnPath Query LocalTurn
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {M : Word A.edges} {v : Fin n} (p : BookPath A B r rep)
    {Y : (separated B.graph B.model.T B.model.w).State}
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)

include p in
theorem block_count {E : Finset (Fin B.edges)} {W : Word 2}
    (eq : (∑ j, bit (W j)) = ∑ i ∈ E, B.graph.incidence v i * bit (M (rep.edge i))) :
    (∑ j, (W j).toNat) = (picked (A.graph.slots (A.graph.double M) false v) ∩
      E.image (fun i => Fin.castAdd 2 (rep.edge i))).card := by
  let X := A.graph.slots (A.graph.double M) false v
  let t (i : Fin B.edges) := Fin.castAdd 2 (rep.edge i)
  have inj : Function.Injective t := fun _ _ e => p.coordinates.1 (Fin.castAdd_injective _ _ e)
  have pick : picked X ∩ E.image t = (E.image t).filter fun i => X i = true := by
    ext; simp [and_comm]
  change _ = (picked X ∩ E.image t).card
  rw [pick,card_filter,sum_image inj.injOn]
  apply Nat.cast_injective (R := ℚ)
  have bits (a : Bool) : (a.toNat : ℚ) = bit a := by cases a <;> simp [bit]
  rw [Nat.cast_sum,Nat.cast_sum]
  simp only [bits,eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [X,t,Graph.incidence,p.coordinates.2.1,Graph.star_old]
  split <;> simp [bit]

include p ref in
theorem page_count (P : ↥B.model.T) (a : Fin 3) :
    (∑ j, (pageSplit (Y (.inl P)) a j).toNat) =
    (picked (A.graph.slots (A.graph.double M) false ((triOrder P.val).u a)) ∩
      pageGroup rep P).card := by
  apply p.block_count
  exact (pageSplit_sum (triOrder P.val) (Y (.inl P)) a).symm.trans (ref.load (.inl P) _)

theorem page_positions (P : ↥B.model.T) (a : Fin 3) :
    (univ.filter fun j => (triOrder P.val).u (pagePair j).1 = (triOrder P.val).u a) =
      univ.image (fun b => pagePair.symm (a,b)) := by
  ext j
  simp only [mem_filter,mem_univ,true_and,(triOrder P.val).vertex_injective.eq_iff,mem_image]
  constructor
  · intro eq
    exact ⟨(pagePair j).2,by rw [← eq,Prod.mk.eta,pagePair.symm_apply_apply]⟩
  rintro ⟨b,rfl⟩
  rw [pagePair.apply_symm_apply]

theorem single_positions (e : Fin B.edges) (a : Fin 2) :
    (univ.filter fun j => edgeEnd B.graph e j = edgeEnd B.graph e a) = {a} := by
  ext j
  have ne := (B.graph.ordered e).ne
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [edgeEnd,ne,ne.symm]

end TriangleFree.Forest.Stage.BookPath
