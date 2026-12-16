-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectToll

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}


/-- A terminal is a parity projection of the two occupied-slot bits at
each hub. At every other vertex the two labels are kept distinguishable.
The statement below also permits other lists of parity projections. -/
def Boundary (P : Model G β) (T : Finset (Fin n)) (e : Fin m)
    (L : List (ParitySite (n+n))) (Z : Pick G) (B : Word (n+n)) : Prop :=
  P.PickOK T e Z ∧ ∃ A : Word (n+n), pieceCount G T e Z = Tag.units (Fin.append id id) A ∧
    ParitySites.project L A = B

structure Gate (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (L : List (ParitySite (n+n))) where
  S : Finset (Word (n+n))
  F : Word (n+n) → ℚ
  exchange : TriangleFree.Exchange S F
  bound : ∀ Z B, P.Boundary T e L Z B → B ∈ S ∧ P.pieceValue T own a b e Z ≤ F B
  attained : ∀ B ∈ S, ∃ Z, P.Boundary T e L Z B ∧ P.pieceValue T own a b e Z = F B

theorem HubPlan.gate (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (L : List (ParitySite (n+n))) :
    Nonempty (P.Gate T own a b e L) := by
  obtain ⟨k,H,edge,page,C⟩ := G.cut (P.ledger T e)ᶜ
  let loc : Fin (n+n) → Fin n := Fin.append id id
  let c := H.toll (P.pieceWeight T own a b e ∘ edge) (P.pieceCharge T a b e page)
    (P.pieceFee T own a b e)
  have slots (X : Word m) (A : Word (n+n)) :
      H.Slots loc A (X ∘ edge) ↔ P.PickOK T e (P.decodeBook T e X) ∧
        pieceCount G T e (P.decodeBook T e X) = Tag.units loc A := by
    rw [Slots,R.piece_iff l ev he C X,funext_iff,funext_iff]
    exact and_congr_right fun _ => forall_congr' fun i => by
      rw [R.piece_degree l ev he C X,← Tag.units_cast,Nat.cast_inj]
  obtain ⟨J,exchange,bound,attain⟩ := H.toll_valuation loc
    (P.pieceWeight T own a b e ∘ edge) _ _ (R.piece_pos l ev he page) (P.pieceFee_nn T own a b e) L
  refine ⟨⟨_,J,exchange,?_,?_⟩⟩
  · rintro Z B ⟨ok,A,cnt,rfl⟩
    obtain ⟨X,rfl⟩ := R.realize_pick l ev he ok
    have hs := (slots X A).mpr ⟨ok,cnt⟩
    exact ⟨mem_image_of_mem _ (H.slot_le loc c hs).1,
      (R.piece_toll l ev he C X).ge.trans (bound _ _ hs)⟩
  intro B hB
  obtain ⟨A,Y,hs,eq,sc⟩ := attain _ hB
  obtain ⟨X,rfl,_⟩ := C.extend Y
  obtain ⟨ok,cnt⟩ := (slots X A).mp hs
  exact ⟨_,⟨ok,A,cnt,eq⟩,(R.piece_toll l ev he C X).symm.trans sc⟩

theorem HubPlan.pick_cap (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (Z : Pick G) (ok : P.PickOK T e Z) :
    ∀ i, pieceCount G T e Z i ≤ 2 := by
  obtain ⟨k,H,edge,page,C⟩ := G.cut (P.ledger T e)ᶜ
  obtain ⟨X,rfl⟩ := R.realize_pick l ev he ok
  intro i
  have cap := (R.piece_iff l ev he C X).mpr ok i
  rw [R.piece_degree l ev he C X] at cap
  exact_mod_cast cap

end TriangleFree.Forest.Model
