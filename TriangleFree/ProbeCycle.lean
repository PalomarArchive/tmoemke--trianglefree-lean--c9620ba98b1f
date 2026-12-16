-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Binary

@[expose] public section

/-! Extract a simple directed cycle from the support of a positive
circulation. Loops are allowed, as are parallel edges. A minimal
nonempty set closed under a fixed successor at each head is enough. -/
namespace TriangleFree.Trails
open Finset
variable {E V : Type} [DecidableEq E] {I : Finset E}

theorem orbit (h : I.Nonempty) (f : E → E) (closed : ∀ i ∈ I, f i ∈ I) :
    ∃ B : Finset E, B.Nonempty ∧ B ⊆ I ∧ B.image f = B ∧ Set.InjOn f B := by
  classical
  let choices := I.powerset.filter fun B => B.Nonempty ∧ B.image f ⊆ B
  have hi : I ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,?_⟩
    exact image_subset_iff.mpr closed
  obtain ⟨B,hB,least⟩ := choices.exists_min_image card ⟨I,hi⟩
  obtain ⟨sub,ne,hf⟩ := mem_filter.mp hB
  have le : B ⊆ I := mem_powerset.mp sub
  have mem : B.image f ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hf le), ne.image _, ?_⟩
    exact image_subset_iff.mpr (fun x hx => mem_image_of_mem f (hf hx))
  have eq := eq_of_subset_of_card_le hf (least _ mem)
  exact ⟨B,ne,le,eq,card_image_iff.mp (congrArg card eq)⟩

structure Cycle (s t : E → V) (B : Finset E) : Prop where
  nonempty : B.Nonempty
  sources : Set.InjOn s B
  targets : Set.InjOn t B
  balance : ∀ g : V → ℤ, ∑ i ∈ B, (g (t i) - g (s i)) = 0

variable (s t : E → V)

theorem cycle_of_successor (h : I.Nonempty)
    (step : ∀ i ∈ I, ∃ j ∈ I, s j = t i) :
    ∃ B ⊆ I, Cycle s t B := by
  classical
  obtain ⟨a,ha⟩ := h
  have next (x : V) : ∃ j ∈ I, (∃ i ∈ I, t i = x) → s j = x := by
    by_cases hit : ∃ i ∈ I, t i = x
    · obtain ⟨i,hi,rfl⟩ := hit
      obtain ⟨j,hj,hij⟩ := step i hi
      exact ⟨j,hj,fun _ => hij⟩
    · exact ⟨a,ha,fun z => (hit z).elim⟩
  choose f hf using next
  obtain ⟨B,ne,sub,eq,inj⟩ := orbit ⟨a,ha⟩ (fun i => f (t i)) (fun i _ => (hf (t i)).1)
  have link (i : E) (hi : i ∈ B) : s (f (t i)) = t i := (hf _).2 ⟨i,sub hi,rfl⟩
  refine ⟨B,sub,ne,?_,?_,?_⟩
  · intro i hi j hj e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (eq.symm ▸ (show i ∈ B from hi) :
      i ∈ B.image (fun i => f (t i)))
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (eq.symm ▸ (show j ∈ B from hj) :
      j ∈ B.image (fun i => f (t i)))
    exact congrArg f ((link p hp).symm.trans (e.trans (link q hq)))
  · intro i hi j hj e
    exact inj hi hj (congrArg f e)
  · intro g
    rw [sum_sub_distrib, sub_eq_zero]
    have e : ∑ i ∈ B.image (fun i => f (t i)), g (s i) = ∑ i ∈ B, g (t i) := by
      rw [sum_image inj]
      exact sum_congr rfl fun i hi => congrArg g (link i hi)
    rwa [eq,eq_comm] at e

theorem cycle_of_circulation (h : I.Nonempty) (w : E → ℤ) (pos : ∀ i ∈ I, 0 < w i)
    (flow : ∀ g : V → ℤ, ∑ i ∈ I, w i * (g (t i) - g (s i)) = 0) :
    ∃ B ⊆ I, Cycle s t B := by
  classical
  refine cycle_of_successor s t h ?_
  intro i hi
  by_contra! no
  let g (x : V) : ℤ := if x = t i then 1 else 0
  have le := single_le_sum (f := fun j => w j * (g (t j) - g (s j)))
    (fun j hj => by
      simp only [g, no j hj, ↓reduceIte, sub_zero]
      split <;> simp [(pos j hj).le]) hi
  rw [flow] at le
  exact (pos i hi).not_ge (by simpa [g,no i hi] using le)

end TriangleFree.Trails
