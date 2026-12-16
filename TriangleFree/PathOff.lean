-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTraceInsert

@[expose] public section

/-!
Projecting disjoint sites away from a path keeps all of its output
bits. Its bonuses therefore commute with maximization in every fiber.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {m h : ℕ}

theorem project_bit (L : List (ParitySite m)) (P : Fin h → Finset (Fin m)) (b : Word h)
    (off : ∀ s ∈ L, ∀ t, s.i ∉ P t ∧ s.j ∉ P t) (U : Word m) (t : Fin h) :
    siteBit P b (ParitySites.project L U) t = siteBit P b U t := by
  unfold siteBit parity
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have eq := ParitySites.outside (L := L) (k := i) (fun s hs =>
    ⟨fun e => (off s hs t).1 (e ▸ hi),fun e => (off s hs t).2 (e ▸ hi)⟩) U
  rw [eq]

theorem project_fee (L : List (ParitySite m)) (S : Finset (Word m)) (F : Word m → ℝ)
    (P : Fin h → Finset (Fin m)) (b : Word h) (a : Prices ℝ h)
    (off : ∀ s ∈ L, ∀ t, s.i ∉ P t ∧ s.j ∉ P t) :
    FiberMax S (withFees F P b a) (ParitySites.project L)
      (withFees (ParitySites.score L S F) P b a) := by
  have hf := ParitySites.fiber L S F
  constructor
  · intro U hU
    simp only [withFees,project_bit L P b off]
    exact add_le_add_left (hf.bound U hU) _
  intro V hV
  obtain ⟨U,hU,rfl,eq⟩ := hf.attained V hV
  exact ⟨U,hU,rfl,by simp only [withFees,eq,project_bit L P b off]⟩

end TriangleFree.Search.Position
