-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarCritical

@[expose] public section

/-! Strict slack for triangles at a critical objective and a quantitative
lower bound on every spoke and spine price of a retained page. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]

theorem gain_le_edge (P : Model G β) {K : G.Page} (pos : 0 < P.gain K)
    {e : Fin m} (he : e ∈ K.val) : P.gain K ≤ P.w e := by
  obtain ⟨x,hx,paid,all⟩ := P.gain_witness pos
  have sub (j) (h : deleteEdge x.1 e j = true) : x.1 j = true := by
    by_cases hj : j = e <;> simp [deleteEdge,hj] at h
    exact h
  have valid : P.Valid 0 (deleteEdge x.1 e,x.2) := by
    constructor
    · intro L hl bad
      by_cases eq : L = K
      · subst L
        have := bad e he; simp [deleteEdge] at this
      · exact hx.1 L (mem_erase.mpr ⟨eq,hl⟩) (fun j hj => sub j (bad j hj))
    · intro v
      exact (add_le_add_left (add_le_add_left (G.degree_mono sub v) _) _).trans (hx.2 v)
  have le := P.pay_le valid
  change value P.w (deleteEdge x.1 e) + P.O.score x.2 ≤ _ at le
  rw [value_deleteEdge P.w x.1 (all _ he)] at le
  unfold pay at paid
  linarith

end TriangleFree.Forest.Model

namespace TriangleFree.Graph
open Query Finset
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m}

noncomputable def triple (i j l : Fin m) : Vec m := δ i + δ j + δ l

theorem triple_value (i j l : Fin m) (N : Word m) :
    value (triple i j l) N = bit (N i) + bit (N j) + bit (N l) := by
  simp [triple,δ,value,add_mul,sum_add_distrib]

theorem triple_le {i j l : Fin m} (ht : G.Triangle i j l)
    {N : Word m} (hn : G.Feasible N) : value (triple i j l) N ≤ 2 := by
  rw [triple_value]
  have h := hn.2 i j l ht
  by_cases a : N i = true
  · by_cases b : N j = true
    · rw [h a b,a,b]; norm_num [bit]
    · rw [Bool.eq_false_iff.mpr b,a]; cases N l <;> norm_num [bit]
  · rw [Bool.eq_false_iff.mpr a]; cases N j <;> cases N l <;> norm_num [bit]

theorem Critical.triangle_slack (h : G.Critical k M w) (hk : 3 ≤ k)
    {i j l : Fin m} (ht : G.Triangle i j l) :
    ∃ N ∈ ties G.family M w, bit (N i) + bit (N j) + bit (N l) < 2 := by
  have mem := h.best.1
  have le := triple_le ht ((G.mem_family _).mp mem)
  rcases le.lt_or_eq with lt | tight
  · exact ⟨M,(mem_ties _ _ _ _).mpr ⟨mem,rfl⟩,by rwa [← triple_value]⟩
  have best : Best G.family (triple i j l) M :=
    ⟨mem,fun Z hz => (triple_le ht ((G.mem_family _).mp hz)).trans_eq tight.symm⟩
  have nonzero : triple i j l ≠ 0 := by
    intro hz
    simp [hz,value] at tight
  have small : G.Sparse k (triple i j l) := by
    refine ⟨{(G.edge i).1,(G.edge i).2},?_,fun e he => ?_⟩
    · have hsize := card_insert_le (G.edge i).1 ({(G.edge i).2} : Finset (Fin n))
      rw [card_singleton] at hsize
      omega
    · by_cases hi : i = e
      · subst e; simp
      by_cases hj : j = e
      · subst e; simp [← ht.1]
      by_cases hl : l = e
      · subst e; simp [← ht.2.1]
      simp [triple,δ,hi,hj,hl] at he
  obtain ⟨N,hn,lt⟩ := h.escapes _ best nonzero (.inr (.inl small))
  rw [tight,triple_value] at lt
  exact ⟨_,hn,lt⟩

end TriangleFree.Graph
