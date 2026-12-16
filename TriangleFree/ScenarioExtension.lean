-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ScenarioDouble
public import TriangleFree.ScenarioMatrix

@[expose] public section

/-! Split in the original family first. Each remaining pair then has
a two-unit profile and a canonical indecomposable doubled lift. -/
namespace TriangleFree.Graph
open Query Forest DoubleWord
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M N : Word m}

theorem profile_atom (hm : G.Feasible M) (hn : G.Feasible N)
    (ne : N ≠ M) (hi : Indecomposable G.family M N) (hk : 0 < k) :
    ∃ p : Profile n, p.shift = G.degree M - G.degree N ∧
      (G.degreeBlock M k p).Projects (diff M N) := by
  obtain ⟨step,even⟩ := G.indecomposable_degree hm hn hi
  obtain ⟨p,hp⟩ := step.profile
  let same := decide (p.shift = 0)
  have he : same = true ↔ G.degree M = G.degree N := by
    simp only [same,decide_eq_true_eq,hp,sub_eq_zero]
  let B := G.targeted M N same
  obtain ⟨hb,ind⟩ := G.targeted_lift hm hn hi same he
  have fst : first B = N := G.first_targeted _ _ _
  obtain ⟨tags,legal⟩ := G.system_labels hm k B hb (fun h => ne (fst.symm.trans h)) ind
  have delta (v : Fin n) : G.degree M v - p.shift v = G.degree N v := by
    rw [hp,Pi.sub_apply]; ring
  refine ⟨p,hp,?_⟩
  apply Query.point (D := G.starSpec (G.Fixed M p)) hk (G.encodeStar hb tags) ?_
    (fun i => (G.encode_pick hb tags (G.Fixed M p) i).trans (congrFun fst i))
  intro s hs reports
  refine ⟨G.encode_ok hb tags reports,legal s hs reports,hp.symm ▸ even,?_,?_,?_⟩
  · intro v a ha
    rw [← reports v a ha,delta]
    change ((G.starEdges (first B) v).card : ℚ) = _
    rw [fst,G.card_starEdges]
  · intro v a ha
    rw [← reports v a ha]
    change G.starEdges (second B) v =
      if p.shift = 0 then G.starEdges M v else G.starEdges (first B) v
    rw [fst,G.second_targeted]
    by_cases h : p.shift = 0 <;> simp [same,h]
  · intro v a ha
    rw [← reports v a ha,delta]
    change slack₀ B v = _ ∧ slack₁ B v = _
    rw [G.slack₀_targeted,G.slack₁_targeted]
    simp [double]

theorem profile_extends (hm : G.Feasible M) (hk : 0 < k) :
    (G.profileSystem k M).Extends G.family M := by
  refine ⟨m,G.family,M,id,(G.mem_family M).mpr hm,rfl,fun N h => ⟨N,h,rfl⟩,?_⟩
  intro N hn ne hi
  obtain ⟨p,_,h⟩ := G.profile_atom hm ((G.mem_family _).mp hn) ne hi hk
  exact G.profile_include h

theorem profile_forward (hm : G.Feasible M) (hk : 0 < k) {y : Vec m}
    (hy : InCone G.family M y) : G.cone M (G.profileSystem k M) y :=
  G.cone_forward (G.profile_extends hm hk) y hy

end TriangleFree.Graph
