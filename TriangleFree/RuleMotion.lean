-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleReport
public import TriangleFree.MarkCap
public import TriangleFree.WireHybrid

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x z : Transcript n k} {ι : Fin m → Fin k} {K : H.Page}
    {u v : Fin n} {U V : Finset (Fin n)} {e i j : Fin m}
    {D : Finset (Fin m)} {Q : H.StepRule ι M D} {R : G.TurnRule M}
    (same : ∀ i, H.edge i = G.edge (ι i))
    (hl : (H.edge e).1 ∈ U) (hr : (H.edge e).2 ∈ U)
    (he : e ∈ K.val) (vis : ∀ i ∈ K.val, tint (M ∘ ι) (reported x ∘ ι) i = true)

include same hl hr he vis

/-- Each vertex at which a turn may be needed on a visible page
is itself a center of this book chart, including a leaf's tip. -/
theorem chart_sites (V : Finset (Fin n)) :
    K.sites ⊆ G.centers M (reported x) U V := by
  obtain ⟨_,j,_,F,L,eq⟩ := (H.links_edge e).spokes K he
  have hj : j ∈ K.val := by simp [eq]
  have ne : j ≠ e := by
    intro sameEdge
    subst j
    exact L.ne ((H.links_edge e).right_eq F)
  obtain ⟨i,w,hw,h,sub⟩ := Page.third he hj ne hl hr
  have link : G.Links (ι j) w i := by
    unfold Links at h ⊢
    rwa [← same]
  apply sub.trans
  rw [insert_subset_iff]
  refine ⟨mem_union_right _ (mem_biUnion.mpr ⟨w,hw,G.mem_nearby.mpr ?_⟩),
    fun _ hi => mem_union_left _ (mem_union_left _ hi)⟩
  rw [unionAdj,link.paint,link.paint]
  exact Bool.or_eq_true_iff.mp (vis j hj)

variable (held : Q.Held R) (hm : G.Feasible M)
    (read : G.Completed M U V x z) (ok : G.Admissible M z)
include held hm read ok

theorem ChartTurn.motion (act : ChartTurn G U V x Q v i j) (hi : i ∈ K.val) :
    let a := Fin.castAdd 2 (ι i)
    let b := Fin.castAdd 2 (ι j)
    v ∈ G.centers M (reported x) U V ∧ AtSite H i v ∧ AtSite H j v ∧
    R.turns x v false a = b ∧ R.turns x v false b = a ∧
    R.signs x v false b = -R.signs x v false a ∧
    (R.signs x v false a = 1 ∨ R.signs x v false a = -1) := by
  have hu : (H.edge e).1 ∈ G.centers M (reported x) U V :=
    mem_union_left _ (mem_union_left _ hl)
  obtain ⟨W,key,p⟩ := act.request same hu (.inl rfl) he hi vis
  have hit := (Q.valid _ _ _ _ p).2.1
  have site : v ∈ K.sites := hit.elim (fun h => h ▸ (K.sites_of_mem hi).1)
    (fun h => h ▸ (K.sites_of_mem hi).2)
  have hv := chart_sites same hl hr he vis V site
  exact ⟨hv,hit,(Q.valid _ _ _ _ ((Q.pairs W v).swap p)).2.1,
    held.motion hm read ok hv (held.transfer read read ok hu hv key p) p⟩

end TriangleFree.Forest.Model
