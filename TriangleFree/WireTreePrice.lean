-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardTotal

@[expose] public section

/-! A linear ledger on the original edge bits. Each chord is charged at
a fixed tree partner independent of the word. This ledger need not agree
cell by cell with any chosen maximizing book state. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d : Fin m} {K : G.Page} {X : Word m}

noncomputable def anchor (P : Model G β) (T : Finset (Fin n)) (K : G.Page) : Fin m :=
  if h : ∃ e ∈ P.treeEdges T, e ∈ K.val then h.choose else
    K.val.min' (by obtain ⟨i,j,k,_,eq⟩ := K.property; exact ⟨i,by simp [eq]⟩)

theorem anchor_mem (P : Model G β) (h : K ∈ P.chords T X) :
    P.anchor T K ∈ P.treeEdges T ∧ P.anchor T K ∈ K.val := by
  obtain ⟨_,w,u,v,e,f,g,F,hf,_⟩ := mem_chords.mp h
  have ex : ∃ e ∈ P.treeEdges T, e ∈ K.val := ⟨f,hf,by simp [F.eq]⟩
  rw [anchor,dite_eq_left ex]
  exact ex.choose_spec

abbrev BookIndex (P : Model G β) (T : Finset (Fin n)) := ↥(P.treeEdges T) ⊕ ↥T

noncomputable def bookLinear (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (e : Fin m) (X : Word m) : ℚ :=
  P.oldSpokes T own X e - P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) +
    ∑ K ∈ P.charged T X (P.anchor T) e, P.pagePrice a b K

noncomputable def hubLinear (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (i : Fin n) (X : Word m) : ℚ :=
  P.assigned T own i / 2 * (P.occupied T X i : ℚ)

noncomputable def pieceLinear (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) : P.BookIndex T → Word m → ℚ
  | .inl e => P.bookLinear T own a b e.val
  | .inr i => P.hubLinear T own i.val

noncomputable def removedCoeff (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (v : P.BookIndex T) : Vec m :=
  fun j => P.pieceLinear T own a b v (Graph.single j)

def bookSites (P : Model G β) (T : Finset (Fin n)) : P.BookIndex T → Finset (Fin n)
  | .inl e => {(G.edge e.val).1,(G.edge e.val).2}
  | .inr i => {i.val}

theorem bookSites_card (P : Model G β) (T : Finset (Fin n)) (v : P.BookIndex T) :
    (P.bookSites T v).card ≤ 2 := by
  rcases v with e|i
  · exact card_le_two
  simp [bookSites]

theorem HubPlan.pieceLinear_sum (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (X : Word m) :
    (∑ v, P.pieceLinear T own a b v X) = ∑ j ∈ P.removed T, P.w j * bit (X j) := by
  have ch : (∑ e ∈ P.treeEdges T, ∑ K ∈ P.charged T X (P.anchor T) e, P.pagePrice a b K) =
      ∑ K ∈ P.chords T X, P.pagePrice a b K := by
    simp only [charged,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun K hk => by simp [(P.anchor_mem hk).1]
  have tree (e) (he : e ∈ P.treeEdges T) : (P.w e - P.half T own e) * bit (X e) =
      P.budget a b e / 2 * bit (X e) := by
    rw [R.tree_weight l ev (G.links_edge e) he,half]
    ring
  have chord := fun K (hk : K ∈ P.chords T X) =>
    R.chord_balance l ev (P.chordOf_spec l hk).1 (mem_chords.mp hk).1
  have old := R.removed_price l ev X
  rw [sum_congr rfl tree,sum_congr rfl chord,sum_sub_distrib (s := P.chords T X)] at old
  rw [Fintype.sum_sum_type]
  change ((∑ e ∈ (P.treeEdges T).attach, P.bookLinear T own a b e.val X) +
    ∑ i ∈ T.attach, P.hubLinear T own i.val X) = _
  rw [sum_attach (P.treeEdges T) (fun e => P.bookLinear T own a b e X),
    sum_attach T (fun i => P.hubLinear T own i X)]
  simp only [bookLinear,hubLinear,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [ch,P.routed_sum T X (fun e => P.budget a b e / 2)]
  linarith only [old]

theorem HubPlan.removedCoeff_sum (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (j : Fin m) : (∑ v, P.removedCoeff T own a b v j) =
      if j ∈ P.removed T then P.w j else 0 := by
  simpa [removedCoeff,Graph.single,bit,mul_ite] using R.pieceLinear_sum l ev (Graph.single j)

end TriangleFree.Forest.Model
