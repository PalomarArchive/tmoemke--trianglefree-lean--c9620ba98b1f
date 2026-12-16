-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleGlue
public import TriangleFree.DoubleDecode

@[expose] public section

/-! Exactness on graphs admitting a width certificate. The finite sample
space in the proof is a witness for the reverse inclusion only. -/
namespace TriangleFree.Graph
open Query Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m)
    {test : Finset (Fin n × Star m) → Prop}
    (width : G.WidthBelow k) (P : Law (Fin n) (Star m) k) (sound : Sound (G.starSpec test) P)
include width sound

theorem width_mixture (M : Word m) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℚ) (X : Ω → Word m),
      (∀ o, 0 ≤ q o) ∧ (∑ o, q o) = 1 ∧ (∀ o, 0 < q o → G.Feasible (X o)) ∧
        ∀ i, gain (G.starSpec test) M P.mass i = ∑ o, q o * diff M (X o) i := by
  obtain ⟨bags,layout,vertices,edges⟩ := width
  let empty : Small m := ⟨∅,by simp⟩
  let a₀ : Star m := (empty,empty,false,false,fun _ => 0)
  obtain ⟨Ω,inst,q,Y,nn,real⟩ := layout.realize P a₀
  refine ⟨Ω,inst,q,fun o => G.readEdges (Y o),nn,(real ∅ layout.empty).unit a₀,?_,?_⟩
  · intro o pos
    apply G.readEdges_feasible
    intro i
    obtain ⟨B,hb,u,v⟩ := edges i
    have sub : {(G.edge i).1, (G.edge i).2} ⊆ B := by
      intro t ht
      rcases mem_insert.mp ht with rfl|e
      · exact u
      · exact (mem_singleton.mp e).symm ▸ v
    have size := layout.small B hb
    have pt := ((real B hb).restrict size sub).positive nn pos
    exact (sound _ (by rw [stamp_card]; exact (card_le_card sub).trans size) pt).1
  · intro i
    obtain ⟨B,hb,hv⟩ := vertices (G.edge i).1
    have sub : {(G.edge i).1} ⊆ B := singleton_subset_iff.mpr hv
    have read := (real B hb).restrict (layout.small B hb) sub
    simp only [gain,starSpec,← read.singleton,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro o _
    rw [sum_eq_single (Y o (G.edge i).1)]
    · simp [diff,readEdges,mul_comm]
    · intro a _ ne
      rw [ite_eq_right (Ne.symm ne), mul_zero]
    · intro no
      exact (no (mem_univ _)).elim

theorem width_bound {M : Word m} (w : Vec m) (best : Best G.family w M) :
    dot w (gain (G.starSpec test) M P.mass) ≤ 0 := by
  obtain ⟨Ω,inst,q,X,nn,_,feas,eq⟩ := G.width_mixture width P sound M
  simp only [dot,eq,mul_sum]
  rw [sum_comm]
  apply sum_nonpos
  intro o _
  have reindex : (∑ i, w i * (q o * diff M (X o) i)) = q o * dot w (diff M (X o)) := by
    rw [dot,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [reindex, dot_diff]
  rcases (nn o).eq_or_lt with hz|pos
  · rw [← hz, zero_mul]
  · have le := best.2 _ ((G.mem_family _).mpr (feas o pos))
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr le)

end TriangleFree.Graph
