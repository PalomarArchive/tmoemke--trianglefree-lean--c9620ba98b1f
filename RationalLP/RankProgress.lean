-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankBox
public import RationalLP.RankRound
public import RationalLP.RankCredit
public import RationalLP.RankDet
public import RationalLP.RankLimit

@[expose] public section

/-! A short solution bounds the length of any sequence of failed queries. There is no assumption on how the oracle chooses among violated rows.
The real matrix U is used only in the proof. The search stores A and y. -/
namespace RationalLP.Strict
open Matrix
variable {m N t : ℕ} {L : ℕ} {R : (Fin m → ℤ) → Prop}
  {A : Matrix (Fin m) (Fin m) ℤ} {y : Fin m → ℤ}

/-- A sequence of failed prices and the corresponding integer updates. -/
inductive Failures (R : (Fin m → ℤ) → Prop) (N : ℕ) :
    ℕ → Matrix (Fin m) (Fin m) ℤ → (Fin m → ℤ) → Prop
  | start : Failures R N 0 1 0
  | step {t A y M} (prev : Failures R N t A y) (feas : R M)
      (bad : M ⬝ᵥ (y ᵥ* A) ≤ 0) :
      Failures R N (t+1) (contract N (roundRow N (A *ᵥ M)) * A)
        (y + roundRow N (A *ᵥ M))

private theorem Failures.invariant (h : Failures R N t A y)
    (out : Small R L) (hm : 0 < m) (hN : 0 < N) (ht : t ≤ N^2) :
    budget N t y ∧ ∃ U : Matrix (Fin m) (Fin m) ℝ,
      (1 + 1 / (block m N : ℝ)) ^ t ≤ U.det ∧
      ∀ z, Safe R L z →
        credit N t (height m L) y (U *ᵥ z) ∧
        ∀ M, R M → 0 < (U *ᵥ z) ⬝ᵥ castRow (A *ᵥ M) := by
  induction h with
  | start =>
    refine ⟨by simp [budget,castRow,dotProduct],1,by simp,?_⟩
    intro z hz
    refine ⟨fun i => ?_,fun M hM => ?_⟩
    · simpa [castRow,dotProduct] using hz.size i
    · simpa using hz.pos _ hM
  | @step t A y M prev feas bad ih =>
    have ht' : t ≤ N^2 := by omega
    obtain ⟨b,U,det,inv⟩ := ih ht'
    let u := A *ᵥ M
    have hu : u ≠ 0 := by
      obtain ⟨z,hz,_⟩ := out.simplex
      have pos : 0 < (U *ᵥ z) ⬝ᵥ castRow u := (inv z hz).2 M feas
      intro eq
      simp [eq,castRow,dotProduct] at pos
    have r := roundRow_spec hm hN hu
    have nonpos : y ⬝ᵥ u ≤ 0 := by
      rw [dotProduct_comm,← dotProduct_mulVec] at bad
      exact bad
    refine ⟨budget_step hm hN ht' b r nonpos,expand N (roundRow N u) * U,?_,?_⟩
    · rw [det_mul,pow_succ']
      exact mul_le_mul (expand_det hm hN r) det (by positivity)
        ((show (0:ℝ) ≤ 1 + 1 / (block m N : ℝ) by positivity).trans (expand_det hm hN r))
    · intro z hz
      obtain ⟨c,ok⟩ := inv z hz
      rw [← mulVec_mulVec]
      have hh : 0 < height m L := by unfold height; positivity
      refine ⟨credit_step hm hN ht' hh (budget_bound hm hN ht' b) c r (ok M feas),?_⟩
      intro B hB
      rw [← mulVec_mulVec, expand_pair hm hN r]
      exact mul_pos (by unfold denom block scale; positivity) (ok B hB)

theorem Failures.exhausted (hm : 0 < m)
    (h : Failures R (rounds m L) ((rounds m L)^2) A y) : ¬ Small R L := by
  intro out
  have hn := rounds_pos hm L
  obtain ⟨b,U,det,inv⟩ := h.invariant out hm hn le_rfl
  have hh : 0 < height m L := by unfold height; positivity
  have bd := safe_matrix out U (fun z hz =>
    credit_bound hm hn le_rfl hh (budget_bound hm hn le_rfl b) (inv z hz).1)
  exact (limit_det (L:=L) hm U bd).not_ge det

end RationalLP.Strict
