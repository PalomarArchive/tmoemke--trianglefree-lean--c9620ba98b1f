-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TollScore
public import TriangleFree.ShiftConformal

@[expose] public section

/-! A coordinate deficit belongs to some part of a conformal partition.
Exchanging that part preserves the prohibitions common to both inputs
and cannot decrease their total toll score. -/
namespace TriangleFree.Graph
open Finset Forest
open scoped Classical
variable {n m : ℕ}

theorem part_deficit {α : Type} {C : Finset α} {d : α → Vec n} {x y : Vec n} {v : Fin n}
    (total : (∑ U ∈ C, d U) = x - y) (lt : x v < y v) :
    ∃ U ∈ C, d U v < 0 := by
  by_contra! nonneg
  have le : 0 ≤ (∑ U ∈ C, d U) v := by
    rw [Finset.sum_apply]
    exact sum_nonneg nonneg
  rw [total,Pi.sub_apply] at le
  exact lt.not_ge (sub_nonneg.mp le)

theorem toll_swap (G : Graph n m) (w : Vec m) (D : G.Page → ℚ) (η : Vec n)
    (pos : ∀ K, 0 ≤ D K) (nn : ∀ v, 0 ≤ η v) : G.SwapAt (G.toll w D η) := by
  intro X Y a b v lt
  let T := univ.filter fun K => ¬G.Filled K X ∧ ¬G.Filled K Y
  have x : G.Avoids T X := fun _ h => (mem_filter.mp h).2.1
  have y : G.Avoids T Y := fun _ h => (mem_filter.mp h).2.2
  obtain ⟨C,h⟩ := G.conformal_partition a b x y
  obtain ⟨U,hu,neg⟩ := part_deficit h.total lt
  have sub : ({U} : Finset _) ⊆ C := singleton_subset_iff.mpr hu
  obtain ⟨short,even,fit⟩ := h.small U hu
  obtain ⟨ha,hb,sp,da,db,bounds,total⟩ := h.exchange sub
  obtain ⟨ca,cb⟩ := h.exchange_cap a b sub
  rw [h.sum_mark sub,sum_singleton] at da db
  exact ⟨_,_,_,short,even,fit,neg,da,db,ca,cb,G.toll_le w D η pos nn ha hb sp bounds total⟩

end TriangleFree.Graph
