-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReorderFiber

@[expose] public section

/-!
Projecting any prefix of any permutation of the block changes only
the parity biases. We keep the original incidence matrix, including
the erased coordinates which are now constant. In particular every
height bound still uses the original columns.
-/
namespace TriangleFree.Dual.Reorder
open ParitySites

variable {m d : ℕ} {S : Finset (Word m)} {F G H : Word m → ℝ} {X : Word m}
    {P : Fin d → Finset (Fin m)} {a : Prices ℝ d} {b : Word d}
    {L R K : List (ParitySite m)}

theorem pair_perm (pair : L.Pairwise ParitySite.Apart) (order : L.Perm R) :
    R.Pairwise ParitySite.Apart :=
  (order.pairwise_iff (R := ParitySite.Apart)
    (fun h => ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩)).mp pair

theorem project_perm (pair : L.Pairwise ParitySite.Apart) (order : L.Perm R) :
    project L = project R := by
  have pair' := pair_perm pair order
  funext X k
  by_cases used : ∃ s ∈ L, k = s.i ∨ k = s.j
  · obtain ⟨s,hs,rfl | rfl⟩ := used
    · exact (simultaneous pair X s hs).1.trans
        (simultaneous pair' X s (order.mem_iff.mp hs)).1.symm
    exact (simultaneous pair X s hs).2.trans
      (simultaneous pair' X s (order.mem_iff.mp hs)).2.symm
  have away : ∀ s ∈ L, k ≠ s.i ∧ k ≠ s.j := fun s hs => not_or.mp fun e => used ⟨s,hs,e⟩
  exact (outside away X).trans (outside (fun s hs => away s (order.mem_iff.mpr hs)) X).symm

theorem project_cut (pair : L.Pairwise ParitySite.Apart) (order : L.Perm (R ++ K)) :
    project L = project K ∘ project R := by
  rw [project_perm pair order]
  clear order pair
  induction R with
  | nil => rfl
  | cons s R ih => rw [List.cons_append,project,ih,project,Function.comp_assoc]

theorem cut_fiber (pair : L.Pairwise ParitySite.Apart) (order : L.Perm (R ++ K))
    (pre : FiberMax S F (project R) G) (post : FiberMax S F (project L) H) :
    FiberMax (S.image (project R)) G (project K) H := by
  rw [project_cut pair order] at post
  constructor
  · intro U hu
    obtain ⟨V,hv,rfl,eq⟩ := pre.attained U hu
    rw [← eq]
    exact post.bound V hv
  intro U hu
  rw [Finset.image_image] at hu
  obtain ⟨V,hv,rfl,eq⟩ := post.attained U hu
  have mem := Finset.mem_image_of_mem (project R) hv
  obtain ⟨W,hw,same,val⟩ := pre.attained _ mem
  have le := post.bound W hw
  simp only [Function.comp_apply,same,val] at le
  exact ⟨_,mem,rfl,le_antisymm le (eq ▸ pre.bound V hv)⟩

theorem retarget (b : Word d) (both : ∀ s ∈ R, ∀ t, s.i ∈ P t ↔ s.j ∈ P t) :
    ∃ c : Word d, ∀ U, siteBit P c (project R U) = siteBit P b U := by
  choose z hz using fun t => parity_offset (P t) (fun s hs => both s hs t)
  have read (t) : ∃ x : Bool, (if x then (1:ZMod 2) else 0) =
      (if b t then 1 else 0) - z t := by
    rcases result_zero_or_one ((if b t then 1 else 0) - z t) with e | e
    · exact ⟨false,e.symm⟩
    exact ⟨true,e.symm⟩
  choose c hc using read
  refine ⟨c,fun U => ?_⟩
  funext t
  rw [siteBit,siteBit,hc,hz,← add_assoc,sub_add_cancel]

theorem project_peak {c : Word d} (pre : FiberMax S F (project R) G)
    (bits : ∀ U, siteBit P c (project R U) = siteBit P b U)
    (hx : MaxWord S (withFees F P b a) X) :
    MaxWord (S.image (project R)) (withFees G P c a) (project R X) := by
  refine ⟨Finset.mem_image_of_mem _ hx.1,fun U hu => ?_⟩
  obtain ⟨V,hv,rfl,eq⟩ := pre.attained U hu
  simp only [withFees,bits,← eq]
  exact (hx.2 V hv).trans (add_le_add_left (pre.bound X hx.1) _)

end TriangleFree.Dual.Reorder
