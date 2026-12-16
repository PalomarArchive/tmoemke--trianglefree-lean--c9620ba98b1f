-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftConformal

@[expose] public section

/-! Any nonempty conformal part of an indecomposable pair must already
contain every changed edge. The degree difference therefore has the
same two-unit bound and parity as one part. -/
namespace TriangleFree.Graph
open Finset
variable {n m : ℕ} (G : Graph n m) {M N : Word m}

theorem indecomposable_single {C : Finset (Finset (Fin m))}
    (hm : G.Feasible M) (hn : G.Feasible N) (hi : Indecomposable G.family M N)
    (h : G.Conformal univ M N C) {U : Finset (Fin m)} (hu : U ∈ C) : C = {U} := by
  have sub := singleton_subset_iff.mpr hu
  obtain ⟨av,bv,sp,_⟩ := h.exchange sub
  obtain ⟨a,b⟩ := h.exchange_cap hm.1 hn.1 sub
  have ok (Z : Word m) (cap : ∀ v, G.degree Z v ≤ 2) (avoid : G.Avoids univ Z) :
      Z ∈ G.family :=
    (G.mem_family _).mpr ((G.feasible_iff_avoids Z).mpr
      ⟨by simpa only [Admits,vacuous,Pi.zero_apply,add_zero] using cap,avoid⟩)
  have diff (V : Finset (Fin m)) (hv : V ∈ C) (i : Fin m) (e : i ∈ V) : M i ≠ N i := by
    have mem : i ∈ C.biUnion id := mem_biUnion.mpr ⟨V,hv,e⟩
    rw [h.cover] at mem
    exact (mem_filter.mp mem).2
  rcases hi _ (ok _ a av) _ (ok _ b bv) sp with eq|eq
  · obtain ⟨i,e⟩ := h.nonempty U hu
    exact (diff U hu i e (by simpa [patch,e] using (congrFun eq i).symm)).elim
  · apply Subset.antisymm _ sub
    intro V hv
    apply mem_singleton.mpr
    by_contra ne
    obtain ⟨i,e⟩ := h.nonempty V hv
    have out : i ∉ U := disjoint_left.mp (show Disjoint V U from h.separate hv hu ne) e
    exact diff V hv i e (by simpa [patch,out] using (congrFun eq i).symm)

theorem indecomposable_degree (hm : G.Feasible M) (hn : G.Feasible N)
    (hi : Indecomposable G.family M N) :
    Forest.Step (G.degree M - G.degree N) ∧ Forest.EvenStep (G.degree M - G.degree N) := by
  obtain ⟨C,h⟩ := G.conformal_partition hm.1 hn.1
    ((G.feasible_iff_avoids _).mp hm).2 ((G.feasible_iff_avoids _).mp hn).2
  rw [← h.total]
  rcases C.eq_empty_or_nonempty with e|⟨U,hu⟩
  · rw [e,sum_empty]
    exact ⟨⟨fun _ => ⟨0,by simp⟩,by simp⟩,⟨0,by simp⟩⟩
  · rw [G.indecomposable_single hm hn hi h hu,sum_singleton]
    exact ⟨(h.small U hu).1,(h.small U hu).2.1⟩

end TriangleFree.Graph
