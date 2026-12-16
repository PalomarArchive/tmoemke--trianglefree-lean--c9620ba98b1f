-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageEdge

@[expose] public section

/-! A selected page on uv contains the spokes to a unique common tip. -/
namespace TriangleFree.Graph
variable {n m : ℕ} {G : Graph n m} {e f g : Fin m} {u v a : Fin n}

theorem Links.cases_ends {i j : Fin n} (h : G.Links e u v) (g' : G.Links e i j) :
    (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  rcases h with h | h <;> rcases g' with h' | h' <;>
    rw [h] at h' <;> simp only [Prod.mk.injEq] at h' <;> first | exact .inl h' | exact .inr h' | exact .inl h'.symm | exact .inr h'.symm

theorem Links.spokes_of_eq {i j : Fin n} (h : G.Links e u v) (K : G.Page)
    (hi : G.Links e i j) (hf : G.Links f i a) (hg : G.Links g j a) (he : K.val = {e,f,g}) :
    ∃ b p q, G.Links p u b ∧ G.Links q v b ∧ K.val = {e,p,q} := by
  rcases h.cases_ends hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,_,_,hf,hg,he⟩
  · exact ⟨_,_,_,hg,hf,by rw [he, Finset.pair_comm f g]⟩

theorem Links.spokes (h : G.Links e u v) (K : G.Page) (he : e ∈ K.val) :
    ∃ a f g, G.Links f u a ∧ G.Links g v a ∧ K.val = {e,f,g} := by
  obtain ⟨i,j,k,⟨hij,hik,hjk⟩,eq⟩ := K.property
  have hi := G.links_edge i
  have hj : G.Links j (G.edge i).1 (G.edge j).2 := hij.symm ▸ G.links_edge j
  have hk : G.Links k (G.edge i).2 (G.edge j).2 := by rw [hik,hjk]; exact G.links_edge k
  rw [eq] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact h.spokes_of_eq K hi hj hk eq
  · exact h.spokes_of_eq K hj hi hk.symm (by rw [eq, Finset.insert_comm])
  · exact h.spokes_of_eq K hk hi.symm hj.symm
      (by rw [eq, Finset.pair_comm j e, Finset.insert_comm i e])

theorem Links.at_put {X : Word m} (h : G.Links e u v)
    (K : G.Page) (hK : ¬∀ i ∈ K.val, X i = true)
    (hK' : ∀ i ∈ K.val, put X e true i = true) :
    ∃ a f g, G.Links f u a ∧ G.Links g v a ∧ K.val = {e,f,g} ∧ X f = true ∧ X g = true := by
  have mem : e ∈ K.val := by
    by_contra hn
    apply hK
    intro i hi
    have ne : i ≠ e := by rintro rfl; exact hn hi
    simpa [put_of_ne ne] using hK' i hi
  obtain ⟨a,f,g,hf,hg,hval⟩ := h.spokes K mem
  have nef := hf.apart h hg.ne.symm
  have neg := hg.apart h.symm hf.ne.symm
  rw [hval] at hK'
  exact ⟨_,_,_,hf,hg,hval,by simpa [put_of_ne nef] using hK' f (by simp),
    by simpa [put_of_ne neg] using hK' g (by simp)⟩

theorem Avoids.put_safe {T : Finset G.Page} {X : Word m} (hx : G.Avoids T X)
    (h : G.Links e u v)
    (safe : ∀ a f g, G.Links f u a → G.Links g v a → X f = true → X g = true → False) :
    G.Avoids T (put X e true) := by
  intro K hk sel
  obtain ⟨a,f,g,hf,hg,_,xf,xg⟩ := h.at_put K (hx K hk) sel
  exact safe a f g hf hg xf xg

theorem Avoids.put_free {T : Finset G.Page} {X : Word m} (hx : G.Avoids T X)
    (h : G.Links e u v) (hx0 : G.degree X u ≤ 0) : G.Avoids T (put X e true) :=
  hx.put_safe h fun _ _ _ hf _ sel _ =>
    Bool.false_ne_true ((hf.absent hx0).symm.trans sel)

end TriangleFree.Graph
