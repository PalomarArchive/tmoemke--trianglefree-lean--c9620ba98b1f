-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarClosed
public import TriangleFree.ShiftFacesBase
public import TriangleFree.NetSquareBase
public import TriangleFree.VisibleSat

@[expose] public section

/-!
A square of the incumbent and two new edges to a fifth vertex.
A three-star condition forces both edges to be singletons. This separates
the common-edge assertion for true pairs from the local sign argument.
-/
namespace TriangleFree.Graph
open Visible Finset Query DoubleWord
variable {n m : ℕ} {G : Graph n m} {M N : Word m}
    {u v a b i z : Fin n} {e f : Fin m}
    {s : Finset (Fin n × Star m)} {t : Star m}

structure RedSquare (G : Graph n m) (M N : Word m) (u v a b i : Fin n) : Prop where
  uv : u ≠ v
  ab : a ≠ b
  ai : a ≠ i
  bi : b ≠ i
  ua : G.paint M u a = true
  ub : G.paint M u b = true
  va : G.paint M v a = true
  vb : G.paint M v b = true
  ui : G.paint N u i = true
  vi : G.paint N v i = true
  absent : ¬G.unionAdj M N u v

theorem RedSquare.swap (h : G.RedSquare M N u v a b i) : G.RedSquare M N v u a b i := by
  refine ⟨h.uv.symm,h.ab,h.ai,h.bi,h.va,h.vb,h.ua,h.ub,h.vi,h.ui,?_⟩
  rw [unionAdj,G.paint_symm M v u,G.paint_symm N v u]
  exact h.absent

/-- The order of the two opposite vertices is arbitrary, so the test
applies at both. Only the stars at these vertices and at i are needed. -/
def SquareClause (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m)) : Prop :=
  ∀ u v a b i, innerQuery s u → innerQuery s v → innerQuery s i →
    G.RedSquare M (reported s) u v a b i →
    G.paint (reported s) u a = true ∨ G.paint (reported s) u b = true

theorem squareClause_encode {B : DoubleWord n m} (hb : G.DoubleFeasible B)
    (tags : Fin n → Fin 8 → Fin 3) (r : Reports (G.encodeStar hb tags) s)
    (common : ∀ u v a b i, G.RedSquare M (first B) u v a b i →
      G.paint (first B) u a = true ∨ G.paint (first B) u b = true) :
    G.SquareClause M s := by
  intro u v a b i hu hv _ h
  have U (x : Fin n) : G.paint (reported s) u x = G.paint (first B) u x := by
    rw [G.innerView_reported hb tags r,G.inner_paint _ u hu]
  have V (x : Fin n) : G.paint (reported s) v x = G.paint (first B) v x := by
    rw [G.innerView_reported hb tags r,G.inner_paint _ v hv]
  rw [U,U]
  apply common u v a b i
  refine ⟨h.uv,h.ab,h.ai,h.bi,h.ua,h.ub,h.va,h.vb,?_,?_,?_⟩
  · rw [← U]; exact h.ui
  · rw [← V]; exact h.vi
  · rw [unionAdj,← U]; exact h.absent

theorem square_neighbors (d : G.degree M u ≤ 2) (ha : G.paint M u a = true)
    (hb : G.paint M u b = true) (ab : a ≠ b) (hz : G.paint M u z = true) :
    z = a ∨ z = b := by
  by_contra! h
  rw [G.degree_paint] at d
  have le := (Visible.subset_sum (G.paint M) u {z,a,b}).trans d
  rw [sum_insert (by simp [h.1,h.2]),sum_insert (by simp [ab]),sum_singleton] at le
  norm_num [ha,hb,hz,bit] at le

theorem square_read (ok : G.starOK s) (coh : Coherent s) (ht : (u,t) ∈ s)
    (hu : (G.edge e).1 = u ∨ (G.edge e).2 = u) (onEdge : reported s e = true) :
    e ∈ t.1.val := by
  obtain ⟨v,p,hp,h⟩ := (reported_iff e).mp onEdge
  exact (ok.1.consensus coh e hp ht (ok.1.incident v p hp e h) hu).mp h

theorem square_cap (ok : G.starOK s) (coh : Coherent s) (hu : innerQuery s u) :
    G.degree (reported s) u ≤ 2 := by
  obtain ⟨t,ht⟩ := hu
  rw [← G.card_starEdges]
  have sub : G.starEdges (reported s) u ⊆ t.1.val := by
    intro e he
    obtain ⟨inc,sel⟩ := (G.mem_starEdges _ _ _).mp he
    exact square_read ok coh ht inc sel
  exact_mod_cast (Finset.card_le_card sub).trans t.1.property

theorem square_apart (h : G.paint M u v = true) : u ≠ v := by
  rintro rfl
  rw [G.paint_irrefl] at h
  contradiction

theorem RedSquare.isolated (h : G.RedSquare M N u v a b i)
    (hm : G.Feasible M) (du : G.degree N u ≤ 2) (di : G.degree N i ≤ 2)
    (common : G.paint N u a = true ∨ G.paint N u b = true) (he : G.Links e u i) :
    M e = false ∧ ¬∃ S, Tri (G.unionAdj M N) S ∧ (G.edge e).1 ∈ S ∧ (G.edge e).2 ∈ S := by
  constructor
  · rw [← he.paint M]
    apply Bool.eq_false_iff.mpr
    intro sel
    exact (square_neighbors (hm.1 u) h.ua h.ub h.ab sel).elim h.ai.symm h.bi.symm
  rintro ⟨S,tri,hs,ht⟩
  have pair : u ∈ S ∧ i ∈ S := by
    rcases he with he | he <;> rw [he] at hs ht
    · exact ⟨hs,ht⟩
    · exact ⟨ht,hs⟩
  have hn : ¬ S ⊆ {u,i} := by
    intro small
    have le := card_le_card small
    rw [tri.1] at le
    simp [he.ne] at le
  obtain ⟨z,hz,off⟩ := Finset.not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at off
  have side : z = a ∨ z = b := by
    rcases tri.sub pair.1 hz (Ne.symm off.1) with r | q
    · exact square_neighbors (hm.1 u) h.ua h.ub h.ab r
    rcases common with c | c
    · exact .inl ((square_neighbors du c h.ui h.ai q).resolve_right off.2)
    · exact .inr ((square_neighbors du c h.ui h.bi q).resolve_right off.2)
  have sides : G.paint M z u = true ∧ G.paint M z v = true := by
    rw [G.paint_symm M z u,G.paint_symm M z v]
    rcases side with rfl | rfl
    · exact ⟨h.ua,h.va⟩
    · exact ⟨h.ub,h.vb⟩
  rcases tri.sub hz pair.2 off.2 with r | q
  · exact (square_neighbors (hm.1 z) sides.1 sides.2 h.uv r).elim
      (square_apart h.ui).symm (square_apart h.vi).symm
  · rw [G.paint_symm] at q
    have iu := (G.paint_symm N i u).trans h.ui
    have iv := (G.paint_symm N i v).trans h.vi
    exact (square_neighbors di iu iv h.uv q).elim (square_apart sides.1) (square_apart sides.2)

theorem RedSquare.single (h : G.RedSquare M (reported s) u v a b i)
    (hm : G.Feasible M) (ok : G.starOK s) (coh : Coherent s)
    (cl : G.SquareClause M s) (hu : innerQuery s u) (hv : innerQuery s v)
    (ht : (i,t) ∈ s) (he : G.Links e u i) : G.newSingle M s t e := by
  have hi : innerQuery s i := ⟨t,ht⟩
  obtain ⟨old,iso⟩ := h.isolated hm (square_cap ok coh hu) (square_cap ok coh hi)
    (cl u v a b i hu hv hi h) he
  refine ⟨old,square_read ok coh ht ?_ ((he.paint _).symm.trans h.ui),?_,iso⟩
  · rcases he with he | he <;> simp [he]
  · unfold innerEdge
    rcases he with he | he <;> simp [he,hu,hi]

theorem SquareClause.signs (cl : G.SquareClause M s)
    (hm : G.Feasible M) (ok : G.starOK s) (coh : Coherent s) (pair : G.squareOK M s)
    (hu : innerQuery s u) (hv : innerQuery s v) (ht : (i,t) ∈ s)
    (h : G.RedSquare M (reported s) u v a b i)
    (he : G.Links e u i) (hf : G.Links f v i) :
    G.newSingle M s t e ∧ G.newSingle M s t f ∧
    G.readSign (G.double M) i t false (Fin.castAdd 2 f) =
    -G.readSign (G.double M) i t false (Fin.castAdd 2 e) := by
  have left := h.single hm ok coh cl hu hv ht he
  have right := h.swap.single hm ok coh cl hv hu ht hf
  exact ⟨left,right,pair i t ht e f (he.symm.apart hf.symm h.uv) left right⟩

end TriangleFree.Graph
