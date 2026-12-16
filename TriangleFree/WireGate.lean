-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SlotPorts
public import TriangleFree.SlotForward
public import TriangleFree.WireBookLoad

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X : Word m}

structure BookGates (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n) (a b : Fin n) where
  gate : ∀ e : ↥(P.treeEdges T), P.Gate T own a b e.val (projectAt G e.val)

theorem HubPlan.make_gates (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange) :
    Nonempty (P.BookGates T own a b) :=
  ⟨⟨fun e => (R.gate l ev e.property _).some⟩⟩

namespace BookGates
variable (J : P.BookGates T own a b) {Y : Selection G}

noncomputable abbrev grid : BookPanel n m where
  E := P.treeEdges T
  T := T
  S e := (J.gate e).S
  F e := (J.gate e).F
  ex e := (J.gate e).exchange
  rate i := P.assigned T own i / 2

noncomputable abbrev panel := J.grid.net

abbrev row (A : J.panel.State) (e : ↥(P.treeEdges T)) : Word (n+n) := A (.inl e)

/-- Each named pick realizes its own projected book word. The two
ordinary positions of every hub record its actual use. -/
structure Fits (Y : Selection G) (A : J.panel.State) : Prop where
  uses : ∀ i : ↥T, J.grid.slots A i = (Y.use i.val).val
  picks : ∀ e : ↥(P.treeEdges T), P.Boundary T e.val (projectAt G e.val)
    (Y.picks e.val) (J.row A e)

theorem parity_iff (V : ↥(P.treeEdges T) → Word (n+n))
    (picks : ∀ e : ↥(P.treeEdges T), P.Boundary T e.val (projectAt G e.val)
      (Y.picks e.val) (V e)) (i : ↥T) :
    Even ((∑ e : ↥(P.treeEdges T), (V e (Fin.castAdd n i.val)).toNat) + (Y.use i.val).val) ↔
    Even ((∑ e ∈ P.treeEdges T, pieceCount G T e (Y.picks e) i.val) + (Y.use i.val).val) := by
  rw [← sum_attach (P.treeEdges T) (fun e => pieceCount G T e (Y.picks e) i.val)]
  exact even_totals univ _ _ (fun e _ => (P.boundary_hub (picks e) i.property).2) _

variable {J} {A : J.panel.State}

theorem Fits.load (h : J.Fits Y A) (v : Fin n) :
    J.panel.load A v = (P.bookLoad T Y v : ℚ) := by
  simp only [P.bookLoad_picks]
  by_cases hv : v ∈ T
  · rw [ite_eq_left hv,J.grid.load_hub A (i := ⟨v,hv⟩),h.uses]
  rw [ite_eq_right hv,J.grid.load_tip A hv,Nat.cast_sum,← sum_attach (P.treeEdges T)]
  exact sum_congr rfl fun e _ =>
    congrArg (fun x : ℕ => (x : ℚ)) (P.boundary_tip e.property (h.picks e) hv)

theorem Fits.score (h : J.Fits Y A) :
    J.panel.score A = (∑ i ∈ T, P.assigned T own i / 2 * (Y.use i).val) +
      ∑ e : ↥(P.treeEdges T), (J.gate e).F (J.row A e) := by
  rw [J.grid.score_eq,← sum_attach T]
  exact congrArg (· + ∑ e : ↥(P.treeEdges T), (J.gate e).F (J.row A e))
    (sum_congr rfl fun i _ => by rw [h.uses i])

theorem Fits.lower (h : J.Fits Y A) :
    P.bookScore T own a b Y ≤ J.panel.score A := by
  rw [h.score,bookScore,← sum_attach (P.treeEdges T)]
  exact add_le_add le_rfl (sum_le_sum fun e _ => ((J.gate e).bound _ _ (h.picks e)).2)

theorem Fits.exact (h : J.Fits Y A) (attain : ∀ e : ↥(P.treeEdges T),
    P.pieceValue T own a b e.val (Y.picks e.val) = (J.gate e).F (J.row A e)) :
    J.panel.score A = P.bookScore T own a b Y := by
  rw [h.score,bookScore,← sum_attach (P.treeEdges T)]
  exact congrArg (_ + ·) (sum_congr rfl fun e _ => (attain e).symm)

end BookGates
end TriangleFree.Forest.Model
