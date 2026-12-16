-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestFork
public import TriangleFree.ForestRebate
public import TriangleFree.PageShared

@[expose] public section

/-! Acyclicity for the entire graph of strong and tied edges.
Maximizing the singleton deletion loss finds a leaf in every subgraph. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k : Fin n} {e : Fin m}

structure Laws (P : Model G β) : Prop where
  exchange : P.Exchange
  slack : P.Slack
  pages : P.Indispensable

theorem Laws.sharedBound (l : P.Laws) : P.SharedBound :=
  fun hk hl ne ek el => P.shared l.exchange l.pages hk hl ne ek el

def Adj (P : Model G β) (i j : Fin n) : Prop :=
  ∃ e, G.Links e i j ∧ P.Eligible e

def Mark (P : Model G β) (i j : Fin n) : Prop := P.Adj i j ∧ P.rho i j < P.z j

/-- Child first, parent second. Doubly marked edges are reserved as roots. -/
def Parent (P : Model G β) (j i : Fin n) : Prop := P.Mark i j ∧ ¬ P.Mark j i

theorem Adj.symm (h : P.Adj i j) : P.Adj j i := by
  obtain ⟨e,he,ht⟩ := h
  exact ⟨e,he.symm,ht⟩

theorem Adj.ne (h : P.Adj i j) : i ≠ j := by
  obtain ⟨_,he,_⟩ := h
  exact he.ne

theorem Laws.marked (l : P.Laws) (h : P.Adj i j) : P.Mark i j ∨ P.Mark j i := by
  have hh := h
  obtain ⟨e,he,ht⟩ := h
  have hl := P.rebate_nonneg l.exchange l.sharedBound he ht
  have hr := P.rho_eq he ht
  have hq := ht.1
  rw [P.q_eq he] at hq
  unfold rebate at hl
  by_cases hj : P.rho i j < P.z j
  · exact .inl ⟨hh,hj⟩
  · refine .inr ⟨hh.symm,?_⟩
    rw [P.rho_symm j i]
    linarith

theorem Laws.unique (l : P.Laws) (h : P.Mark i j) (g : P.Mark k j) : i = k := by
  obtain ⟨⟨_,he,ht⟩,hi⟩ := h
  obtain ⟨⟨_,hf,hu⟩,hk⟩ := g
  exact P.single_mark l.exchange l.slack he hf ht hu hi hk

theorem Laws.prices (l : P.Laws) (p : P.Parent j i) (h : G.Links e i j) :
    P.Eligible e ∧ P.rho i j = P.z i ∧ P.z i < P.z j ∧ P.w e = P.z j - P.rebate i j ∧
      (P.Strong e → P.rebate i j = 0) := by
  have ht : P.Eligible e := by
    obtain ⟨f,hf,hu⟩ := p.1.1
    rwa [h.unique hf]
  have hi : P.rho i j = P.z i := by
    refine le_antisymm (P.rho_le l.exchange l.slack i j) (le_of_not_gt fun hlt => ?_)
    exact p.2 ⟨p.1.1.symm, by rwa [P.rho_symm j i]⟩
  refine ⟨ht,hi,hi.symm.trans_lt p.1.2,?_,fun hs =>
    P.outward_rebate l.exchange l.slack l.sharedBound h hs hi⟩
  unfold rebate
  linarith [P.rho_eq h ht]

theorem Laws.increase (l : P.Laws) (p : P.Parent j i) : P.z i < P.z j := by
  obtain ⟨e,he,_⟩ := p.1.1
  exact (l.prices p he).2.2.1

theorem Laws.towards_max (l : P.Laws) (h : P.Adj i j) (hz : P.z i ≤ P.z j) :
    P.Mark i j := by
  rcases l.marked h with a | b
  · exact a
  · exact Classical.byContradiction fun c => hz.not_gt (l.increase ⟨b,c⟩)

/-- The leaf characterization of a finite forest. In particular any
cycle would supply a nonempty vertex set contradicting this property. -/
def Acyclic (R : Fin n → Fin n → Prop) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∃ j ∈ s, ∀ i ∈ s, ∀ k ∈ s, R i j → R k j → i = k

theorem Laws.forest (l : P.Laws) : Acyclic P.Adj := by
  intro s hs
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image P.z hs
  exact ⟨j,hj,fun i hi k hk h g =>
    l.unique (l.towards_max h (hmax i hi)) (l.towards_max g (hmax k hk))⟩

theorem Laws.shared_forest (l : P.Laws) : Acyclic (fun i j =>
    ∃ e, G.Links e i j ∧ ∃ K ∈ P.T, ∃ L ∈ P.T, K ≠ L ∧ e ∈ K.val ∧ e ∈ L.val) := by
  intro s hs
  obtain ⟨j,hj,hleaf⟩ := l.forest s hs
  refine ⟨j,hj,fun i hi k hk a b => hleaf i hi k hk ?_ ?_⟩
  · obtain ⟨e,h,K,hK,L,hL,ne,ek,el⟩ := a
    exact ⟨e,h,P.strong_eligible (P.shared_strong l.exchange l.pages hK hL ne ek el)⟩
  · obtain ⟨e,h,K,hK,L,hL,ne,ek,el⟩ := b
    exact ⟨e,h,P.strong_eligible (P.shared_strong l.exchange l.pages hK hL ne ek el)⟩

end TriangleFree.Forest.Model
