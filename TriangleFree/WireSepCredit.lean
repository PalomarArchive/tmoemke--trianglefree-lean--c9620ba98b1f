-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireSepLabels

@[expose] public section

/-! Terminal chart coefficients in the original coordinates. Each edge
surviving the path is counted by exactly one gate, even at vertices with
unboundedly many retained triangles. -/
namespace TriangleFree.Wiring.Separation
open Finset
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k}
    (T : Finset G.Page) (edge : Fin m → Fin k) (w : Vec k)

def sites (i : Index T) : Finset (Fin n) :=
  (block T i).biUnion fun e => {(G.edge e).1, (G.edge e).2}

theorem sites_bound (i : Index T) : (sites T i).card ≤ 3 := by
  cases i with
  | inl K =>
    obtain ⟨a,b,c,⟨ab,ac,bc⟩,eq⟩ := K.val.property
    have sub : sites T (.inl K) ⊆ {(G.edge a).1,(G.edge a).2,(G.edge b).2} := by
      intro v hv
      obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
      change e ∈ K.val.val at he
      simp only [eq,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> simp only [mem_insert,mem_singleton,← ab,← ac,← bc] at hv ⊢ <;> tauto
    apply (card_le_card sub).trans
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
  | inr e =>
    rw [sites,block,singleton_biUnion]
    exact card_le_two.trans (by decide)

def coeff (i : Index T) (e : Fin k) : ℚ :=
  if e ∈ (block T i).image edge then w e else 0

theorem cover (same : ∀ d, G.edge d = H.edge (edge d))
    {i : Index T} {e : Fin k} (h : coeff T edge w i e ≠ 0) :
    (H.edge e).1 ∈ sites T i ∧ (H.edge e).2 ∈ sites T i := by
  have mem : e ∈ (block T i).image edge := by
    by_contra miss
    exact h (ite_eq_right miss)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp mem
  rw [← same]
  exact ⟨mem_biUnion.mpr ⟨_,hd,mem_insert_self ..⟩,
    mem_biUnion.mpr ⟨_,hd,mem_insert_of_mem (mem_singleton_self _)⟩⟩

theorem coeff_sum (inj : Function.Injective edge)
    (sep : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint K.val L.val) (e : Fin k) :
    ∑ i, coeff T edge w i e = if e ∈ univ.image edge then w e else 0 := by
  by_cases live : e ∈ univ.image edge
  · rw [ite_eq_left live]
    obtain ⟨d,_,rfl⟩ := mem_image.mp live
    obtain ⟨i,hi,unique⟩ := partition T sep d
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact ite_eq_left (mem_image_of_mem edge hi)
    intro j _ ne
    apply ite_eq_right
    intro mem
    obtain ⟨f,hf,eq⟩ := mem_image.mp mem
    exact ne (unique j (inj eq ▸ hf))
  rw [ite_eq_right live]
  exact sum_eq_zero fun i _ => ite_eq_right fun h => live (image_mono edge (subset_univ _) h)

theorem coeff_delta (inj : Function.Injective edge) (i : Index T) (M N : Word k) :
    (∑ e, coeff T edge w i e * (bit (N e) - bit (M e))) =
      (∑ d ∈ block T i, w (edge d) * bit (N (edge d))) -
      (∑ d ∈ block T i, w (edge d) * bit (M (edge d))) := by
  simp only [coeff,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [sum_image inj.injOn]
  simp only [mul_sub,sum_sub_distrib]

end TriangleFree.Wiring.Separation
