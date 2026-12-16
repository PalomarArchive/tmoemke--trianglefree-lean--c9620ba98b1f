-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectLeaf
public import TriangleFree.CollectAll
public import TriangleFree.CollectProduct

@[expose] public section

/-! Combine the independent book tables first. Impose parity once on
the aggregate load at each hub and charge that load its half price.
At every outside vertex all occurrences still count separately. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]

def Selection.picks (Y : Selection G) (e : Fin m) : Pick G := (Y.p e,Y.U e,Y.V e)

theorem legal_picks (P : Model G β) (T : Finset (Fin n)) (Y : Selection G) :
    P.Legal T Y ↔ (∀ e ∈ P.treeEdges T, P.PickOK T e (Y.picks e)) ∧
      ∀ i ∈ T, Even ((∑ e ∈ P.treeEdges T, pieceCount G T e (Y.picks e) i) + (Y.use i).val) := by
  constructor
  · intro h
    refine ⟨fun e he => ⟨h.leaf e he,h.left e he,h.right e he⟩,?_⟩
    intro i hi
    simpa only [pieceCount,hi,↓reduceIte,Selection.picks] using h.parity i hi
  rintro ⟨ok,parity⟩
  refine ⟨fun e he => (ok e he).1,fun e he => (ok e he).2.1,fun e he => (ok e he).2.2,?_⟩
  intro i hi
  simpa only [pieceCount,hi,↓reduceIte,Selection.picks] using parity i hi

theorem bookLoad_picks (P : Model G β) (T : Finset (Fin n)) (Y : Selection G) :
    P.bookLoad T Y = fun i => if i ∈ T then (Y.use i).val
      else ∑ e ∈ P.treeEdges T, pieceCount G T e (Y.picks e) i := by
  funext i
  by_cases hi : i ∈ T <;> simp only [bookLoad,pieceCount,hi,↓reduceIte,Selection.picks]

theorem books_encoding (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n)
    (pieces : ∀ e ∈ P.treeEdges T,
      Tag.Realizes (P.PickOK T e) (pieceCount G T e) (P.pieceValue T own a b e)) :
    ∃ l, Nonempty (Tag.Encoding (P.books T own a b) l) := by
  have product := Tag.realizes_sum (P.treeEdges T) (P.PickOK T) (pieceCount G T)
    (P.pieceValue T own a b) pieces
  have linked : Tag.Realizes (P.Legal T) (P.bookLoad T)
      (fun Y => ∑ e ∈ P.treeEdges T, P.pieceValue T own a b e (Y.picks e)) := by
    apply (product.hubs T).transfer
    · intro Y hy
      exact ⟨(Y.picks,Y.use),(P.legal_picks T Y).mp hy,P.bookLoad_picks T Y,le_rfl⟩
    rintro ⟨z,u⟩ hz
    let Y : Selection G := ⟨u,fun e => (z e).1,fun e => (z e).2.1,fun e => (z e).2.2⟩
    exact ⟨Y,(P.legal_picks T Y).mpr hz,P.bookLoad_picks T Y,le_rfl⟩
  have priced := linked.price T (fun i => P.assigned T own i / 2)
  apply priced.encoding (P.books T own a b) (fun _ _ => rfl)
  intro Y
  change P.bookScore T own a b Y.val = _
  unfold bookScore
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [bookLoad,ite_eq_left hi]

end TriangleFree.Forest.Model
