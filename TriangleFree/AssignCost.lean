-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustAttach

@[expose] public section

/-! Charge each nonzero rebate to a pendant endpoint, except for the
distinguished edge charged to its first endpoint. Only this edge can
cross a connected subset of order at least two with its owner inside. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k p : Fin n} {T U : Finset (Fin n)} {e f : Fin m}
    {own : Fin m → Fin n}

def Assigns (P : Model G β) (T : Finset (Fin n)) (a b : Fin n) (own : Fin m → Fin n) : Prop :=
  ∀ e ∈ P.treeEdges T,
    (¬ G.Links e a b ∧ ∃ p, P.Tip T (own e) p e) ∨ (own e = a ∧ G.Links e a b) ∨
      P.rebate (G.edge e).1 (G.edge e).2 = 0

noncomputable def assigned (P : Model G β) (T : Finset (Fin n))
    (own : Fin m → Fin n) (v : Fin n) : ℚ :=
  P.z v - ∑ e ∈ (P.treeEdges T).filter (fun e => own e = v), P.rebate (G.edge e).1 (G.edge e).2

theorem link_rebate (P : Model G β) (h : G.Links e a b) :
    P.rebate (G.edge e).1 (G.edge e).2 = P.rebate a b := by
  rcases h with eq|eq
  · rw [eq]
  · simpa only [eq] using P.rebate_symm b a

theorem link_treeEdges (h : G.Links e a b) (g : P.Eligible e) :
    e ∈ P.treeEdges U ↔ a ∈ U ∧ b ∈ U := by
  rw [mem_treeEdges]
  rcases h with eq|eq <;> simp [eq,g,and_comm]

theorem Tip.in_subtree (tip : P.Tip T k p e) (t : P.Tree U)
    (sub : U ⊆ T) (big : 1 < U.card) : e ∈ P.treeEdges U ↔ k ∈ U := by
  rw [link_treeEdges tip.link tip.good]
  refine ⟨And.left,fun hk => ⟨hk,?_⟩⟩
  obtain ⟨j,hj,adj⟩ := t.neighbor hk big
  exact tip.only j (sub hj) adj ▸ hj

theorem Assigns.line (o : P.Assigns T a b own) (h : G.Links e a b) (g : P.Eligible e)
    (t : P.Tree U) (sub : U ⊆ T) (big : 1 < U.card) (f : Fin m) (hf : f ∈ P.treeEdges T) :
    (if own f ∈ U then P.rebate (G.edge f).1 (G.edge f).2 else 0) =
      (if f ∈ P.treeEdges U then P.rebate (G.edge f).1 (G.edge f).2 else 0) +
      (if e = f then (if a ∈ U ∧ b ∉ U then P.rebate a b else 0) else 0) := by
  by_cases eq : e = f
  · subst f
    simp only [link_treeEdges h g,P.link_rebate h]
    rcases o e hf with ⟨no,_⟩|⟨owner,_⟩|zero
    · exact (no h).elim
    · rw [owner]
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha,hb]
    · rw [P.link_rebate h] at zero
      simp [zero]
  rw [ite_eq_right eq,add_zero]
  rcases o f hf with ⟨_,p,tip⟩|⟨_,af⟩|zero
  · simp only [tip.in_subtree t sub big]
  · exact (eq (h.unique af)).elim
  · simp [zero]

theorem assigned_sum (P : Model G β) (T U : Finset (Fin n)) (own : Fin m → Fin n) :
    (∑ v ∈ U, P.assigned T own v) = (∑ v ∈ U, P.z v) -
      ∑ e ∈ P.treeEdges T, (if own e ∈ U then P.rebate (G.edge e).1 (G.edge e).2 else 0) := by
  simp only [assigned,sum_sub_distrib,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq]

theorem Assigns.cost (o : P.Assigns T a b own) (l : P.Laws) (ev : P.EvenExchange)
    (ab : P.Adj a b) (ha : a ∈ T) (hb : b ∈ T) (t : P.Tree U) (sub : U ⊆ T)
    (big : 1 < U.card) : P.loss U = (∑ v ∈ U, P.assigned T own v) +
      (if a ∈ U ∧ b ∉ U then P.rebate a b else 0) := by
  obtain ⟨e,h,g⟩ := ab
  have he := edge_inside h g ha hb
  have inc : P.treeEdges U ⊆ P.treeEdges T := by
    intro f hf
    obtain ⟨gf,x,y⟩ := mem_treeEdges.mp hf
    exact mem_treeEdges.mpr ⟨gf,sub x,sub y⟩
  have cut : (P.treeEdges T).filter (fun f => f ∈ P.treeEdges U) = P.treeEdges U :=
    by rw [filter_mem_eq_inter,inter_eq_right.mpr inc]
  rw [(t.subtree l ev).1,P.assigned_sum,
    sum_congr rfl (o.line h g t sub big),sum_add_distrib,sum_ite_eq,ite_eq_left he,← sum_filter,cut]
  ring

end TriangleFree.Forest.Model
