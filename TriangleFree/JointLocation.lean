-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackPlace

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

namespace BookGates
open LocalTurn
variable (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n k) (e : ↥(P.treeEdges T))

theorem location_page (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (K : H.Page) (hk : K ∈ P.T) (he : e.val ∈ K.val) (v : Fin n) (i j : Fin m)
    (hi : i ∈ K.val) (hj : j ∈ K.val) (ai : AtSite H i v) (aj : AtSite H j v)
    (hv : v ∈ T) : J.location ι R Z x e v i = J.location ι R Z x e v j := by
  by_cases hub : trackHub H e.val v
  · rw [J.location_hub ι R Z x e hub,J.location_hub ι R Z x e hub]
  obtain ⟨w,g,f,lg,lf,eq⟩ := (H.links_edge e.val).spokes K he
  have F : Frame K w (H.edge e.val).1 (H.edge e.val).2 e.val f g :=
    ⟨H.links_edge e.val,lf.symm,lg.symm,by rw [eq,pair_comm]⟩
  have other (p : Fin m) (hp : p ∈ K.val) (a : AtSite H p v) : v = w ∧ (p = f ∨ p = g) := by
    simp only [F.eq,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact (hub (site_ends F.E a)).elim
    · exact ⟨(site_ends F.F a).resolve_right (fun k => hub (.inr k)),.inl rfl⟩
    exact ⟨(site_ends F.H a).resolve_right (fun k => hub (.inl k)),.inr rfl⟩
  obtain ⟨rfl,a⟩ := other i hi ai
  have b := (other j hj aj).2
  have no : ¬AtSite H f (H.edge e.val).1 := fun k =>
    (site_ends F.F k).elim (fun h => hub (.inl h.symm)) F.E.ne
  have yes := at_link lg
  have match' : J.location ι R Z x e v f = J.location ι R Z x e v g := by
    rcases D.classify l ev F hk e.property with ⟨out,_⟩|⟨hf,hg⟩|⟨hg,hf⟩
    · exact (out hv).elim
    all_goals simp [location,hv,hub,no,yes,hf,hg]
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact match' | exact match'.symm

theorem location_outer (K : H.Page) (hk : K ∈ P.T) (he : e.val ∈ K.val)
    (v : Fin n) (i j : Fin m) (hi : i ∈ K.val) (hj : j ∈ K.val)
    (ai : AtSite H i v) (aj : AtSite H j v) (hv : v ∉ T)
    (turn : R.turns x v false (trackAt ι i) = trackAt ι j)
    (rev : R.turns x v false (trackAt ι j) = trackAt ι i) :
    J.location ι R Z x e v i = J.location ι R Z x e v j := by
  obtain ⟨w,g,f,lg,lf,eq⟩ := (H.links_edge e.val).spokes K he
  have F : Frame K w (H.edge e.val).1 (H.edge e.val).2 e.val f g :=
    ⟨H.links_edge e.val,lf.symm,lg.symm,by rw [eq,pair_comm]⟩
  obtain ⟨_,u,t⟩ := mem_treeEdges.mp e.property
  have mem (p : Fin m) (hp : p ∈ K.val) (a : AtSite H p v) : trackAt ι p ∈ J.tipGroup ι e := by
    apply mem_image_of_mem (fun j => Fin.castAdd 2 (ι j))
    simp only [F.eq,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · rcases site_ends F.E a with h|h <;> subst v <;> contradiction
    · have h := (site_ends F.F a).resolve_right fun r => hv (r.symm ▸ t)
      subst w
      exact mem_bookSpokes.mpr ⟨_,_,F.flip.E,K,F.flip.fan_iff.mpr ⟨hk,hv,rfl⟩,F.flip.spoke_id.symm⟩
    have h := (site_ends F.H a).resolve_right fun r => hv (r.symm ▸ u)
    subst w
    exact mem_bookSpokes.mpr ⟨_,_,F.E,K,F.fan_iff.mpr ⟨hk,hv,rfl⟩,F.spoke_id.symm⟩
  rw [J.location_out ι R Z x e hv,J.location_out ι R Z x e hv]
  simp only [trackSlot,turn,rev,ite_eq_left (mem i hi ai),ite_eq_left (mem j hj aj)]

end BookGates

end TriangleFree.Forest.Model
