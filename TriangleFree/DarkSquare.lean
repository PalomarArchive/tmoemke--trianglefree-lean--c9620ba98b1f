-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkOffer
public import TriangleFree.MarkAssignWord

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

def Dry (P : Model G β) (T : Finset (Fin n)) (M : Word m) (e : Fin m) :=
  P.routed T M e = ∅ ∧ ∀ u v, G.Links e u v → P.fan T M e u = ∅

def Twin (G : Graph n m) (M : Word m) (u v : Fin n) :=
  ∃ i j, i ≠ j ∧ G.paint M u i = true ∧ G.paint M u j = true ∧
    G.paint M v i = true ∧ G.paint M v j = true

theorem Twin.symm (p : Twin G M u v) : Twin G M v u := by
  obtain ⟨i,j,ne,a,b,c,d⟩ := p
  exact ⟨i,j,ne,c,d,a,b⟩

theorem Twin.matching (p : Twin G M u v) (cap : ∀ i, G.degree M i ≤ 2)
    (sel : G.paint M u i = true) : G.paint M v i = true := by
  obtain ⟨x,y,ne,a,b,c,d⟩ := p
  by_cases xi : x = i
  · exact xi ▸ c
  by_cases yi : y = i
  · exact yi ▸ d
  exact (G.slim_paint cap u x y i ne xi yi a b sel).elim

theorem Twin.unique (p : Twin G M u v) (q : Twin G M u w) (cap : ∀ i, G.degree M i ≤ 2)
    (uv : u ≠ v) (uw : u ≠ w) : v = w := by
  by_contra vw
  obtain ⟨i,j,_,hi,_,hv,_⟩ := p
  have hw := q.matching cap hi
  rw [G.paint_symm M u i] at hi
  rw [G.paint_symm M v i] at hv
  rw [G.paint_symm M w i] at hw
  exact G.slim_paint cap i u v w uv uw vw hi hv hw

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

theorem HubPlan.twin_of_wet (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (miss : x.1 e = false) (sh : P.Shared e) (wet : ¬ P.Dry T x.1 e)
    (link : G.Links e u v) : Twin G x.1 u v := by
  let i := (G.edge e).1
  let j := (G.edge e).2
  obtain ⟨same,empty|⟨num,full,_⟩⟩ := R.absent_shared l ev hx px he miss sh
  · obtain ⟨unrouted,none⟩ := union_eq_empty.mp empty
    refine (wet ⟨unrouted,?_⟩).elim
    intro w z h
    rcases (G.links_edge e).cases_ends h with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact none
    exact same.symm.trans none
  obtain ⟨K,hk,L,hl,ne⟩ := one_lt_card.mp (show 1 <
      (P.routed T x.1 e ∪ P.fan T x.1 e (G.edge e).1).card by omega)
  obtain ⟨y,c,g,H,sc,sg⟩ := full K hk
  obtain ⟨z,r,s,J,sr,ss⟩ := full L hl
  have twin : Twin G x.1 i j := ⟨y,z,H.tips_ne J ne,(H.H.symm.paint _).trans sg,
    (J.H.symm.paint _).trans ss,(H.F.symm.paint _).trans sc,(J.F.symm.paint _).trans sr⟩
  rcases (G.links_edge e).cases_ends link with ⟨h,k⟩|⟨h,k⟩
  · exact h ▸ k ▸ twin
  exact h ▸ k ▸ twin.symm

end TriangleFree.Forest.Model
