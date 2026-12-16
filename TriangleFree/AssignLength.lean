-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AssignCost
public import TriangleFree.AssignPath
public import TriangleFree.AdjustWeights

@[expose] public section

/-! The two- and three-vertex cases of the cost assignment give the
exact adjusted edge lengths and centered page charges. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {T : Finset (Fin n)} {a b x u v : Fin n}
    {own : Fin m → Fin n} {e f g : Fin m} {K : G.Page}

theorem Assigns.length (o : P.Assigns T a b own) (l : P.Laws) (ev : P.EvenExchange)
    (ab : P.Adj a b) (ha : a ∈ T) (hb : b ∈ T) (he : e ∈ P.treeEdges T) :
    P.adjustedLength (P.assigned T own) e = P.budget a b e := by
  obtain ⟨good,hu,hv⟩ := mem_treeEdges.mp he
  have h := G.links_edge e
  have path := Route.step h good (by simpa using h.ne) (Route.point (P := P) (G.edge e).2)
  have cost := o.cost l ev ab ha hb (path.isTree l)
    (insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩) (by simp [h.ne])
  rw [sum_insert (by simpa using h.ne),sum_singleton] at cost
  have inci (z : Fin n) : G.incidence z e = 1 ↔ z ∈ ({(G.edge e).1,(G.edge e).2} : Finset _) := by
    rw [h.incidence,mem_insert,mem_singleton]
    split <;> simp_all only [zero_ne_one]
  simp only [adjustedLength,budget,q,cost,ne_eq,inci]
  ring

theorem Assigns.centered (o : P.Assigns T a b own) (l : P.Laws) (ev : P.EvenExchange)
    (ab : P.Adj a b) (ha : a ∈ T) (hb : b ∈ T) (H : Frame K x u v e f g)
    (hk : K ∈ P.T) (he : e ∈ P.treeEdges T) (hg : g ∈ P.treeEdges T) :
    P.pagePrice a b K = P.w e + P.w f + P.w g -
      (P.assigned T own x + P.assigned T own u + P.assigned T own v) := by
  have ge := (mem_treeEdges.mp he).1
  have gg := (mem_treeEdges.mp hg).1
  obtain ⟨hu,hv⟩ := (link_treeEdges H.E ge).mp he
  have hx := ((link_treeEdges H.H gg).mp hg).1
  have path := Route.step H.H gg (by simp [H.H.ne,H.F.ne])
    (Route.step H.E ge (by simpa using H.E.ne) (Route.point (P := P) v))
  have sub : ({x,u,v} : Finset _) ⊆ T := insert_subset_iff.mpr
    ⟨hx,insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩⟩
  have cost := o.cost l ev ab ha hb (path.isTree l) sub (by simp [H.H.ne,H.F.ne,H.E.ne])
  rw [sum_insert (by simp [H.H.ne,H.F.ne]),sum_insert (by simpa using H.E.ne),sum_singleton] at cost
  have gain := H.gain_eq hk l.pages
  unfold loss at cost
  simp only [pagePrice,H.touch,mem_insert,mem_singleton] at cost ⊢
  linarith only [gain,cost]

end TriangleFree.Forest.Model
