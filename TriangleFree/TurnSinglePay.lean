-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTriBlend
public import TriangleFree.WireEdge

@[expose] public section

/-! A changed ordinary edge has one trail between its two ports. For
an unchanged edge we can keep a single stationary trail of value zero. -/
namespace TriangleFree.Wiring
open Finset

theorem twin_trail_price (w : ℚ) (u v : Bool) (p q : Fin 2)
    (change : u ≠ v ↔ p ≠ q) :
    Trails.Pays (fun _ : Fin 1 => p) (fun _ => q) {0}
      (edgeCell w).S (fun _ => u) (edgeCell w).F (w * (bit v - bit u)) := by
  apply Trails.pays_of_additive (fun _ => w * (bit v - bit u))
  · simp
  intro _ _ J sub _
  refine ⟨blend (fun _ => u) (fun _ => v) (fun _ => 0) J,(mem_edgeCell w _).mpr rfl,
    blend_realizes _ _ _ J (fun j hj => blend_ends _ _ _ ?_),?_⟩
  · intro i
    have eq := mem_singleton.mp (sub hj)
    simp only [eq,true_and,change]
    exact ⟨fun ne => ⟨by omega,ne⟩,And.right⟩
  by_cases h : 0 ∈ J
  · have eq : J = {0} := Subset.antisymm sub (singleton_subset_iff.mpr h)
    simp [eq,edgeCell_score,blend,mul_sub]
  have eq : J = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
    h ((mem_singleton.mp (sub hj)) ▸ hj)
  simp [eq,edgeCell_score,blend]

theorem twin_trails (w : ℚ) (u v : Bool) (a : Fin 2 → ℤ)
    (opp : a 0 = -a 1) (size : |(a 0 : ℚ)| = |bit v - bit u|) :
    ∃ (I : Finset (Fin 1)) (f g : Fin 1 → Fin 2),
      (∀ j, a j = Trails.net f g I {j}) ∧
      Trails.Pays f g I (edgeCell w).S (fun _ => u) (edgeCell w).F (w * (bit v - bit u)) := by
  by_cases same : u = v
  · subst v
    have zero : a 0 = 0 := by simpa using size
    have zero' : a 1 = 0 := by omega
    refine ⟨{0},fun _ => 0,fun _ => 0,?_,twin_trail_price _ _ _ _ _ (by simp)⟩
    intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [Trails.net,zero,zero']
  have one : |(a 0 : ℚ)| = 1 := by
    rw [size]
    cases u <;> cases v <;> simp [bit] at same ⊢
  have two : a 0 = 1 ∨ a 0 = -1 := by
    exact_mod_cast (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp one
  rcases two with pos|neg
  · have neg : a 1 = -1 := by omega
    refine ⟨{0},fun _ => 1,fun _ => 0,?_,twin_trail_price _ _ _ _ _ (by simp [same])⟩
    intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
      simp [Trails.net,Trails.below,pos,neg]
  have pos : a 1 = 1 := by omega
  refine ⟨{0},fun _ => 0,fun _ => 1,?_,twin_trail_price _ _ _ _ _ (by simp [same])⟩
  intro j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp [Trails.net,Trails.below,pos,neg]

end TriangleFree.Wiring
