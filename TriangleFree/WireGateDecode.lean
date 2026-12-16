-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireGate
public import TriangleFree.WireBookFill

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X : Word m}

namespace BookGates
variable (J : P.BookGates T own a b) {Y : Selection G}

/-- Read every book separately at its actual word. This also handles two
different books meeting a tip in two different slot orders. -/
theorem decode {A : J.panel.State} (ha : J.panel.Valid A) :
    ∃ Y : Selection G, P.Legal T Y ∧ J.Fits Y A ∧
      J.panel.score A = P.bookScore T own a b Y ∧
      ∀ e : ↥(P.treeEdges T), P.pieceValue T own a b e.val (Y.picks e.val) =
        (J.gate e).F (J.row A e) := by
  choose Z bd eq using fun e : ↥(P.treeEdges T) =>
    (J.gate e).attained (J.row A e) (ha.1 (.inl e))
  let z (e : Fin m) : Pick G := if h : e ∈ P.treeEdges T then Z ⟨e,h⟩ else (false,∅,∅)
  let u (i : Fin n) : Fin 3 := if h : i ∈ T then
      ⟨J.grid.slots A ⟨i,h⟩,Nat.lt_succ_of_le (J.grid.slots_le A ⟨i,h⟩)⟩ else 0
  let Y : Selection G := ⟨u,fun e => (z e).1,fun e => (z e).2.1,fun e => (z e).2.2⟩
  have picks (e : ↥(P.treeEdges T)) : Y.picks e.val = Z e := by
    change z e.val = _
    rw [show z e.val = _ from dite_eq_left e.property]
  have fit : J.Fits Y A := by
    constructor
    · intro i
      change J.grid.slots A i = (u i.val).val
      simp only [u,dite_eq_left i.property]
    intro e
    rw [picks]
    exact bd e
  have attain (e : ↥(P.treeEdges T)) :
      P.pieceValue T own a b e.val (Y.picks e.val) = (J.gate e).F (J.row A e) := by
    rw [picks]
    exact eq e
  refine ⟨Y,(P.legal_picks T Y).mpr ⟨fun e he => (fit.picks ⟨e,he⟩).1,?_⟩,fit,
    fit.exact attain,attain⟩
  intro i hi
  apply (parity_iff (J.row A) fit.picks ⟨i,hi⟩).mp
  have par := J.grid.parity ha ⟨i,hi⟩
  rw [fit.uses ⟨i,hi⟩] at par
  exact par

theorem recode (leg : P.Legal T Y) (V : ↥(P.treeEdges T) → Word (n+n))
    (picks : ∀ e : ↥(P.treeEdges T),
      P.Boundary T e.val (projectAt G e.val) (Y.picks e.val) (V e))
    (U : ↥T → Word 2) (cnt : ∀ i : ↥T, (∑ j, (U i j).toNat) = (Y.use i.val).val) :
    let A := J.grid.fillState V U
    J.panel.Valid A ∧ J.Fits Y A ∧ (∀ e, J.row A e = V e) ∧
      ∀ (i : ↥T) (j : Fin 2), A (.inr i) (Fin.natAdd m j) = U i j := by
  refine ⟨J.grid.fill_valid V U (fun e => ((J.gate e).bound _ _ (picks e)).1) ?_,
    ⟨fun i => (J.grid.fill_slots V U i).trans (cnt i),picks⟩,
    J.grid.fill_book V U,J.grid.fill_bit V U⟩
  intro i
  rw [cnt i]
  exact (parity_iff V picks i).mpr (((P.legal_picks T Y).mp leg).2 i.val i.property)

theorem realize (leg : P.Legal T Y) (V : ↥(P.treeEdges T) → Word (n+n))
    (picks : ∀ e : ↥(P.treeEdges T),
      P.Boundary T e.val (projectAt G e.val) (Y.picks e.val) (V e)) :
    ∃ A : J.panel.State, J.panel.Valid A ∧ J.Fits Y A ∧ ∀ e, J.row A e = V e := by
  obtain ⟨A,ha,same,units⟩ := J.grid.fill V
    (fun e => ((J.gate e).bound _ _ (picks e)).1) Y.use
    (fun i => (parity_iff V picks i).mpr (((P.legal_picks T Y).mp leg).2 i.val i.property))
  exact ⟨A,ha,⟨units,fun e => by rw [row,same e]; exact picks e⟩,same⟩

end BookGates
end TriangleFree.Forest.Model
