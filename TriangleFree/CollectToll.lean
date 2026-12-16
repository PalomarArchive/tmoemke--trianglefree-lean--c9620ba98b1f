-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectGraph
public import TriangleFree.CollectTransfer
public import TriangleFree.CollectTriangle
public import TriangleFree.CollectSaturation
public import TriangleFree.CollectValue
public import TriangleFree.CollectPay

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {k : ℕ} {H : Graph n k} {edge : Fin k → Fin m} {page : H.Page → G.Page}

theorem HubPlan.piece_toll (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (C : G.Cut (P.ledger T e)ᶜ H edge page) (X : Word m) :
    H.toll (P.pieceWeight T own a b e ∘ edge) (P.pieceCharge T a b e page)
      (P.pieceFee T own a b e) (X ∘ edge) = P.pieceValue T own a b e (P.decodeBook T e X) := by
  rw [toll,R.piece_value l ev he C X,piece_triangle a b C X,R.piece_fee l ev he C X,P.piece_pay]

theorem HubPlan.realizes_piece (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) :
    Tag.Realizes (P.PickOK T e) (pieceCount G T e) (P.pieceValue T own a b e) := by
  obtain ⟨k,H,edge,page,C⟩ := G.cut (P.ledger T e)ᶜ
  have eq (X : Word m) : pieceCount G T e (P.decodeBook T e X) =
      fun i => ∑ j ∈ univ.filter (fun j => (X ∘ edge) j = true), countAt H i j := by
    funext i
    apply Nat.cast_injective (R := ℚ)
    rw [H.toll_count,R.piece_degree l ev he C X]
  apply (H.toll_table (P.pieceWeight T own a b e ∘ edge) _ _
    (R.piece_pos l ev he page) (P.pieceFee_nn T own a b e)).transfer
  · intro Z ok
    obtain ⟨X,rfl⟩ := R.realize_pick l ev he ok
    exact ⟨X ∘ edge,(R.piece_iff l ev he C X).mpr ok,eq X,(R.piece_toll l ev he C X).ge⟩
  intro Y cap
  obtain ⟨X,rfl,_⟩ := C.extend Y
  exact ⟨P.decodeBook T e X,(R.piece_iff l ev he C X).mp cap,eq X,(R.piece_toll l ev he C X).le⟩

end TriangleFree.Forest.Model
