-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeTree
public import TriangleFree.ProbeCycle

@[expose] public section

/-!
For each nonzero imbalance we include a single directed arc to or
from the parent. Weighting by absolute imbalance certifies a circulation.
Only the orientation and the support are used to choose the next block.
-/
namespace TriangleFree.Trails
open Finset
variable {E : Type} {m : ℕ} (f g : E → Fin m) (I : Finset E)
    {L : Finset (Node m)} {up : Node m → Node m}

def net (T : Node m) : ℤ :=
  ∑ i ∈ I, (below T {g i} - below T {f i})

def augmented (L : Finset (Node m)) : Finset (E ⊕ Node m) :=
  I.disjSum (L.filter fun U => net f g I U ≠ 0)

def tail (up : Node m → Node m) : E ⊕ Node m → Node m
  | .inl i => {f i}
  | .inr U => if 0 < net f g I U then U else up U

def head (up : Node m → Node m) : E ⊕ Node m → Node m
  | .inl i => {g i}
  | .inr U => if 0 < net f g I U then up U else U

def weight : E ⊕ Node m → ℤ
  | .inl _ => 1
  | .inr U => |net f g I U|

theorem arc_parent (H : Hierarchy L up) {U : Node m} (hu : U ∈ L)
    (nz : net f g I U ≠ 0) : up U ∈ L ∧ ∀ T ∈ L, (up U ⊆ T ↔ U ⊆ T ∧ U ≠ T) := by
  apply H.parent U hu
  · by_contra! h
    simp [net,below,h] at nz
  · rintro rfl
    simp [net,below] at nz

theorem augmented_nodes (H : Hierarchy L up) :
    ∀ a ∈ augmented f g I L, tail f g I up a ∈ L ∧ head f g I up a ∈ L := by
  rintro (i | U) ha
  · exact ⟨H.singles _, H.singles _⟩
  · obtain ⟨hu,nz⟩ := mem_filter.mp (inr_mem_disjSum.mp ha)
    have mem := (arc_parent f g I H hu nz).1
    by_cases h : 0 < net f g I U <;> simp [head,tail,h,mem,hu]

theorem weight_pos (L : Finset (Node m)) : ∀ a ∈ augmented f g I L, 0 < weight f g I a := by
  rintro (i | U) ha
  · exact one_pos
  · exact abs_pos.mpr (mem_filter.mp (inr_mem_disjSum.mp ha)).2

theorem arc_cut (H : Hierarchy L up) {U T : Node m} (hu : U ∈ L)
    (nz : net f g I U ≠ 0) (ht : T ∈ L) :
    below T (head f g I up (.inr U)) - below T (tail f g I up (.inr U)) =
      if U = T then (if 0 < net f g I T then -1 else 1) else 0 := by
  have eq := (arc_parent f g I H hu nz).2 T ht
  by_cases same : U = T
  · subst U
    by_cases h : 0 < net f g I T <;> simp [head,tail,h,below,eq]
  · by_cases h : 0 < net f g I U <;> simp [head,tail,h,below,eq,same]

theorem weighted_cut (H : Hierarchy L up) (T : Node m) (ht : T ∈ L) :
    ∑ a ∈ augmented f g I L, weight f g I a *
      (below T (head f g I up a) - below T (tail f g I up a)) = 0 := by
  rw [augmented, sum_disjSum]
  simp only [weight,one_mul,head,tail]
  change net f g I T + ∑ U ∈ L.filter (fun U => net f g I U ≠ 0),
    |net f g I U| * (below T (head f g I up (.inr U)) -
      below T (tail f g I up (.inr U))) = 0
  by_cases nz : net f g I T = 0
  · rw [nz,zero_add]
    refine sum_eq_zero fun U hu => ?_
    obtain ⟨mem,h⟩ := mem_filter.mp hu
    have ne : U ≠ T := by rintro rfl; exact h nz
    rw [arc_cut f g I H mem h ht, ite_eq_right ne, mul_zero]
  · rw [sum_eq_single_of_mem T (mem_filter.mpr ⟨ht,nz⟩)]
    · rw [arc_cut f g I H ht nz ht, ite_eq_left rfl]
      split
      · next h => rw [abs_of_pos h]; ring
      · next h => rw [abs_of_nonpos (not_lt.mp h)]; ring
    · intro U hu ne
      obtain ⟨mem,h⟩ := mem_filter.mp hu
      rw [arc_cut f g I H mem h ht, ite_eq_right ne, mul_zero]

theorem extract [DecidableEq E] (H : Hierarchy L up) (h : I.Nonempty) :
    ∃ B ⊆ augmented f g I L, Cycle (tail f g I up) (head f g I up) B := by
  refine cycle_of_circulation _ _ ?_ (weight f g I) (weight_pos f g I L)
    (flow_of_tests _ _ _ (augmented_nodes f g I H) (weighted_cut f g I H))
  obtain ⟨i,hi⟩ := h
  exact ⟨.inl i,inl_mem_disjSum.mpr hi⟩

end TriangleFree.Trails
