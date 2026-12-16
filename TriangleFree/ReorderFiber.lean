-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReorderBonus

@[expose] public section

/-!
Projecting the tied block keeps the remaining bonuses constant on
each fiber. An exchange to a second site at the same height would
therefore produce an equal-value change on just two post-block marks.
-/
namespace TriangleFree.Dual.Reorder
open ParitySites

variable {m d : ℕ} {S : Finset (Word m)} {F G : Word m → ℝ} {X Y : Word m}
    {P : Fin d → Finset (Fin m)} {a : Prices ℝ d} {b : Word d}
    {L : List (ParitySite m)} {s : ParitySite m}

private theorem parity_head (s : ParitySite m) (C : Finset (Fin m))
    (both : s.i ∈ C ↔ s.j ∈ C) :
    ∃ z, ∀ X, parity C (s.project X) = z + parity C X := by
  by_cases hi : s.i ∈ C
  · have hj : s.j ∈ C.erase s.i := Finset.mem_erase.mpr ⟨s.distinct.symm,both.mp hi⟩
    have parts (W : Word m) : parity C W = (if W s.i then (1:ZMod 2) else 0) +
        ((if W s.j then 1 else 0) + parity ((C.erase s.i).erase s.j) W) := by
      unfold parity
      rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ _ hj]
    have rest (W : Word m) : parity ((C.erase s.i).erase s.j) (s.project W) =
        parity ((C.erase s.i).erase s.j) W := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨b,hk⟩ := Finset.mem_erase.mp hk
      rw [s.outside W (Finset.mem_erase.mp hk).1 b]
    have shift (W : Word m) : parity C (s.project W) =
        (if s.reference then 1 else 0) + parity C W := by
      rw [parts,parts W,rest,s.mark,s.erased]
      have bx : ∀ x y z : Bool, (if xor x (xor y z) then (1:ZMod 2) else 0) =
          (if x then 1 else 0) + ((if y then 1 else 0) + (if z then 1 else 0)) := by decide
      simp only [bx,Bool.false_eq_true,↓reduceIte,zero_add,add_assoc]
    exact ⟨_,shift⟩
  have shift (W : Word m) : parity C (s.project W) = parity C W := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [s.outside W (fun e => hi (e ▸ hk)) (fun e => hi (both.mpr (e ▸ hk)))]
  exact ⟨0,fun W => by rw [shift,zero_add]⟩

theorem parity_offset (C : Finset (Fin m)) (both : ∀ s ∈ L, s.i ∈ C ↔ s.j ∈ C) :
    ∃ z, ∀ X, parity C (project L X) = z + parity C X := by
  induction L with
  | nil => exact ⟨0,fun X => by simp [project]⟩
  | cons s L ih =>
    obtain ⟨z,hz⟩ := parity_head s C (both s List.mem_cons_self)
    obtain ⟨w,hw⟩ := ih (fun t ht => both t (List.mem_cons_of_mem _ ht))
    exact ⟨w+z,fun X => by rw [project,Function.comp_apply,hw,hz,add_assoc]⟩

theorem parity_project (C : Finset (Fin m)) (both : ∀ s ∈ L, s.i ∈ C ↔ s.j ∈ C)
    (eq : project L X = project L Y) : parity C X = parity C Y := by
  obtain ⟨z,hz⟩ := parity_offset C both
  exact add_left_cancel (a := z) (by rw [← hz,← hz,eq])

theorem bonus_project (b : Word d) (a : Prices ℝ d)
    (both : ∀ s ∈ L, ∀ t, s.i ∈ P t ↔ s.j ∈ P t)
    (eq : project L X = project L Y) : bonus P b a X = bonus P b a Y := by
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [siteBit,parity_project (P t) (fun s hs => both s hs t) eq]

theorem attains (fiber : FiberMax S F (project L) G)
    (both : ∀ s ∈ L, ∀ t, s.i ∈ P t ↔ s.j ∈ P t)
    (hx : MaxWord S (withFees F P b a) X) : G (project L X) = F X := by
  obtain ⟨Y,hy,eq,fy⟩ := fiber.attained _ (Finset.mem_image_of_mem _ hx.1)
  have ub : F Y + bonus P b a Y ≤ F X + bonus P b a X := hx.2 Y hy
  rw [fy,bonus_project b a both eq] at ub
  exact le_antisymm (le_of_add_le_add_right ub) (fiber.bound X hx.1)

/-- The hypotheses on the height, the incidence columns and the two
references are local to this cut. No prescribed order among ties enters. -/
theorem recertify (pair : L.Pairwise ParitySite.Apart) (hs : s ∈ L)
    (ex : Exchange S F) (fiber : FiberMax S F (project L) G)
    (both : ∀ s ∈ L, ∀ t, s.i ∈ P t ↔ s.j ∈ P t)
    (nonneg : ∀ t, 0 ≤ a t) (cap : ∀ k, height P a k ≤ height P a s.i)
    (top : ∀ k, height P a k = height P a s.i → ∃ t ∈ L, k = t.i ∨ k = t.j)
    (hx : MaxWord S (withFees F P b a) X) (hy : MaxWord S (withFees F P b a) Y)
    (rx : Clear P b a X s.i) (ry : Clear P b a Y s.i) (diff : X s.i ≠ Y s.i)
    (free : ∀ t ∈ L, s.i ≠ t.i → ∀ A ∈ S.image (project L),
      flip A s.i t.i ∈ S.image (project L) → G (flip A s.i t.i) ≠ G A) :
    Turn S (withFees F P b a) X s.i s.j ∧ F (flip X s.i s.j) = F X := by
  obtain ⟨k,ne,_,h,_,turn,_,fx,_⟩ := highest_exchange ex nonneg cap hx hy rx ry diff
  by_cases eq : k = s.j
  · subst k
    exact ⟨turn,fx⟩
  obtain ⟨t,ht,feeds⟩ := top k h
  have feed : Feeds L k t.i := .inr ⟨t,ht,rfl,feeds⟩
  obtain ⟨neq,projected⟩ := flip_other pair hs ne.symm eq feed
  exfalso
  refine free t ht neq _ (Finset.mem_image_of_mem _ hx.1) ?_ ?_
  · rw [← projected X]
    exact Finset.mem_image_of_mem _ turn.2.1
  rw [← projected X,attains fiber both turn.2,attains fiber both hx,fx]

end TriangleFree.Dual.Reorder
