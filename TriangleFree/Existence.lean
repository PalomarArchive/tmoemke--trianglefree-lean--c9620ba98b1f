-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Run

@[expose] public section

/-! Existence of exact replies. Enumerating a finite family provides a reference
solver for the specification, with no bound on its running time. -/
namespace TriangleFree
variable {m : ℕ} {S : Finset (Word m)} {M : Word m} {K : Vec m → Prop}
  {w : Vec m} {v : ℚ}

/-- The score of a normalized conic combination is bounded by the largest
score of its normalized nonzero generators. -/
theorem upper_of_rays (hx : Exact S M K)
    (bound : ∀ N ∈ S.erase M, dot w (ray M N) ≤ v) : Upper M K w v := by
  intro y hy mass
  obtain ⟨t, ht, rfl⟩ := (hx y).mp hy
  rw [dot_mix] at mass ⊢
  simp only [mass_diff] at mass
  calc
    _ ≤ ∑ N ∈ S, t N * (v * dist M N) := by
      apply Finset.sum_le_sum
      intro N hN
      apply mul_le_mul_of_nonneg_left _ (ht N hN)
      by_cases h : M = N
      · rw [dot_diff, h, (dist_zero_iff N N).mpr rfl]
        simp
      · have hb := bound N (Finset.mem_erase.mpr ⟨Ne.symm h, hN⟩)
        rwa [dot_ray, div_le_iff₀ (dist_pos h)] at hb
    _ = v * ∑ N ∈ S, t N * (dist M N : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = v := by rw [mass, mul_one]

def askWord (S : Finset (Word m)) (M : Word m) (w : Vec m) (v : ℚ)
    (Z : Finset (Fin m)) : Bool :=
  decide (∃ N ∈ S.erase M, dot w (ray M N) = v ∧ ∀ i ∈ Z, M i = N i)

theorem askWord_spec (hx : Exact S M K) (bound : Upper M K w v) (Z : Finset (Fin m)) :
    askWord S M w v Z = true ↔ ZeroFeasible M K w v Z := by
  simp only [askWord, decide_eq_true_eq, Finset.mem_erase]
  constructor
  · rintro ⟨N, ⟨ne, hN⟩, val, agree⟩
    refine ⟨ray M N, ⟨(hx _).mpr (ray_mem M hN), mass_ray ne.symm, val⟩, ?_⟩
    intro i hi
    simp [ray, (diff_zero_iff M N i).mpr (agree i hi)]
  · rintro ⟨y, face, hz⟩
    obtain ⟨N, hN, ne, hface, agree⟩ := face_atom hx bound face
    exact ⟨N, ⟨ne.symm, hN⟩, hface.2.2, fun i hi => agree i (hz i hi)⟩

def referenceReply (S : Finset (Word m)) (w : Vec m) (M : Word m) : Reply m :=
  if h : (S.erase M).Nonempty then
    let scores := (S.erase M).image fun N => dot w (ray M N)
    let v := scores.max' (h.image _)
    some (v, askWord S M w v)
  else none

theorem referenceReply_correct (hx : Exact S M K) (w : Vec m) :
    Correct M K w (referenceReply S w M) := by
  unfold referenceReply
  split
  next h =>
    let scores := (S.erase M).image fun N => dot w (ray M N)
    let v := scores.max' (h.image _)
    have bound : Upper M K w v := upper_of_rays hx fun N hN =>
      Finset.le_max' scores _ (Finset.mem_image_of_mem _ hN)
    obtain ⟨N, hN, val⟩ := Finset.mem_image.mp (scores.max'_mem (h.image _))
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hN
    exact ⟨bound, ⟨ray M N, (hx _).mpr (ray_mem M mem), mass_ray ne.symm, val⟩,
      fun _ => askWord_spec hx bound⟩
  next h =>
    rintro ⟨y, hy, mass⟩
    have impossible := upper_of_rays (w := sign M) (v := 0) hx
      (fun N hN => (h ⟨N, hN⟩).elim) y hy mass
    rw [mass] at impossible
    exact one_pos.not_ge impossible

theorem exists_correct (hx : Exact S M K) (w : Vec m) :
    ∃ r : Reply m, Correct M K w r :=
  ⟨referenceReply S w M, referenceReply_correct hx w⟩

theorem referenceReply_valid (S : Finset (Word m)) (w : Vec m) :
    Valid S w (referenceReply S w) :=
  fun M _ => ⟨InCone S M, fun _ => Iff.rfl, referenceReply_correct (fun _ => Iff.rfl) w⟩

end TriangleFree
