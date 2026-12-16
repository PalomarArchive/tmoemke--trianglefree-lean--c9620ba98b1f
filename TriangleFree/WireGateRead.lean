-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireGateDecode

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X : Word m}

namespace BookGates
variable (J : P.BookGates T own a b) {Y : Selection G}

/-- All reference bookkeeping stays at the original occurrences.
An order for the two tip slots of one book need not agree with an
order for the same vertex at any other book. -/
structure Reads (X : Word m) (A : J.panel.State) : Prop where
  valid : J.panel.Valid A
  load : ∀ i, J.panel.load A i = (P.occupied T X i : ℚ)
  score : (∑ e ∈ P.removed T, P.w e * bit (X e)) ≤ J.panel.score A
  labels : ∀ e : ↥(P.treeEdges T), ∃ B, P.Labels T e.val X B ∧
    J.row A e = ParitySites.project (projectAt G e.val) B

theorem read_chosen (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X)
    (B : ↥(P.treeEdges T) → Word (n+n))
    (labels : ∀ e : ↥(P.treeEdges T), P.Labels T e.val X (B e)) :
    ∃ A : J.panel.State, J.Reads X A ∧ ∀ e : ↥(P.treeEdges T),
      J.row A e = ParitySites.project (projectAt G e.val) (B e) := by
  obtain ⟨Y,leg,loads,score,works⟩ := R.select_all_labels l ev cap avoid
  let V (e : ↥(P.treeEdges T)) := ParitySites.project (projectAt G e.val) (B e)
  obtain ⟨A,valid,fit,rows⟩ :=
    J.realize leg V (fun e => (works _ e.property).2 _ (labels e))
  refine ⟨A,⟨valid,?_,score.trans fit.lower,fun e => ⟨B e,labels e,rows e⟩⟩,rows⟩
  intro i
  rw [fit.load,loads]

theorem read (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X) :
    ∃ A : J.panel.State, J.Reads X A := by
  obtain ⟨_,B,_,_,_,works⟩ := R.select_labels l ev cap avoid
  obtain ⟨A,valid,_⟩ := J.read_chosen R l ev cap avoid (fun e => B e.val)
    (fun e => (works _ e.property).1)
  exact ⟨A,valid⟩

variable {J} {A : J.panel.State}

theorem Reads.book_score (h : J.Reads X A) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange)
    {c : β} (hx : P.Valid 0 (X,c)) (px : P.pay (X,c) = P.opt 0)
    (e : ↥(P.treeEdges T)) :
    (J.gate e).F (J.row A e) = P.quoted T own a b e.val X := by
  obtain ⟨B,labels,eq⟩ := h.labels e
  rw [eq]
  exact (R.gate_equal l ev hx px e.property (J.gate e) labels).2

theorem Reads.tip_count (h : J.Reads X A) (e : ↥(P.treeEdges T)) (hi : i ∉ T) :
    Tag.units (Fin.append id id) (J.row A e) i =
      tips e.val i (P.fan T X e.val (G.edge e.val).1) (P.fan T X e.val (G.edge e.val).2) := by
  obtain ⟨B,labels,eq⟩ := h.labels e
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp e.property
  have iu : i ≠ (G.edge e.val).1 := fun r => hi (r.symm ▸ hu)
  have iv : i ≠ (G.edge e.val).2 := fun r => hi (r.symm ▸ hv)
  have both := project_off G e.val B iu iv
  change _ ∧ _ at both
  rw [eq,← labels.2.2 i iu iv,Tag.units_pair,Tag.units_pair]
  exact congrArg₂ (fun x y : Bool => x.toNat + y.toNat) both.1 both.2

end BookGates
end TriangleFree.Forest.Model
