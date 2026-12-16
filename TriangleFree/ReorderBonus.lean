-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ExposeReverse

@[expose] public section

/-!
Charge the gain of one exchange to its two columns in the incidence
matrix of the remaining parity bonuses. Their common ancestors cancel
term by term. There is no need to identify the first common ancestor.
-/
namespace TriangleFree.Dual.Reorder
noncomputable section

variable {m d : ℕ} {S : Finset (Word m)} {F : Word m → ℝ} {X Y : Word m}
    {P : Fin d → Finset (Fin m)} {a : Prices ℝ d} {b : Word d} {i k : Fin m}

def height (P : Fin d → Finset (Fin m)) (a : Prices ℝ d) (i : Fin m) :=
  ∑ t, if i ∈ P t then a t else 0

def bonus (P : Fin d → Finset (Fin m)) (b : Word d) (a : Prices ℝ d) (X : Word m) :=
  ∑ t, a t * (siteBit P b X t).val

def Clear (P : Fin d → Finset (Fin m)) (b : Word d) (a : Prices ℝ d)
    (X : Word m) (i : Fin m) :=
  ∀ t, i ∈ P t → 0 < a t → siteBit P b X t = 0

/-- At every other site that can lose a bonus, a zero output in
the original word contributes twice the fee above the lower bound. -/
theorem gain_exact (hne : i ≠ k) (nonneg : ∀ t, 0 ≤ a t) (ref : Clear P b a X i) :
    bonus P b a (flip X i k) - bonus P b a X = height P a i - height P a k +
      ∑ t, if i ∉ P t ∧ k ∈ P t ∧ siteBit P b X t = 0 then 2 * a t else 0 := by
  unfold bonus height
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hi : i ∈ P t
  · by_cases hk : k ∈ P t
    · simp [siteBit_keep _ _ hne (iff_of_true hi hk),hi,hk]
    rcases (nonneg t).eq_or_lt with z | pos
    · simp [← z,hi,hk]
    simp [siteBit_flip _ _ _ _ hne,hi,hk,ref t hi pos,ZMod.val_one]
  by_cases hk : k ∈ P t
  · rcases result_zero_or_one (siteBit P b X t) with hz | hz <;>
      simp [siteBit_flip _ _ _ _ hne,hi,hk,hz,ZMod.val_one,
        show (1 : ZMod 2) + 1 = 0 by decide]
    ring
  simp [siteBit_keep _ _ hne (iff_of_false hi hk),hi,hk]

theorem gain_bound (hne : i ≠ k) (nonneg : ∀ t, 0 ≤ a t) (ref : Clear P b a X i)
    (cap : height P a k ≤ height P a i) :
    bonus P b a X ≤ bonus P b a (flip X i k) ∧
    (bonus P b a (flip X i k) = bonus P b a X →
      height P a k = height P a i ∧
      ∀ t, i ∉ P t → k ∈ P t → 0 < a t → siteBit P b X t = 1) := by
  let f (t : Fin d) : ℝ := if i ∉ P t ∧ k ∈ P t ∧ siteBit P b X t = 0 then 2*a t else 0
  have pos (t) : 0 ≤ f t := by unfold f; split <;> linarith [nonneg t]
  have sum : 0 ≤ ∑ t, f t := Finset.sum_nonneg fun t _ => pos t
  have diff : bonus P b a (flip X i k) - bonus P b a X = height P a i - height P a k +
      ∑ t, f t := gain_exact hne nonneg ref
  refine ⟨by linarith,fun eq => ⟨by linarith,fun t hi hk ha => ?_⟩⟩
  rcases result_zero_or_one (siteBit P b X t) with zero | yes
  · have le : f t ≤ ∑ u, f u := Finset.single_le_sum (fun u _ => pos u) (Finset.mem_univ _)
    rw [show f t = 2*a t from ite_eq_left ⟨hi,hk,zero⟩] at le
    linarith
  exact yes

/-- Exchange between opposite references at a highest argument. The
bonus and the score before the bonuses must each be preserved in each
word separately, even when several ancestor fees are present. -/
theorem highest_exchange (ex : Exchange S F) (nonneg : ∀ t, 0 ≤ a t)
    (cap : ∀ k, height P a k ≤ height P a i)
    (hx : MaxWord S (withFees F P b a) X) (hy : MaxWord S (withFees F P b a) Y)
    (rx : Clear P b a X i) (ry : Clear P b a Y i) (diff : X i ≠ Y i) :
    ∃ k, i ≠ k ∧ X k ≠ Y k ∧ height P a k = height P a i ∧
      (∀ t, i ∉ P t → k ∈ P t → 0 < a t → siteBit P b X t = 1 ∧ siteBit P b Y t = 1) ∧
      Turn S (withFees F P b a) X i k ∧ Turn S (withFees F P b a) Y i k ∧
      F (flip X i k) = F X ∧ F (flip Y i k) = F Y := by
  obtain ⟨k,ne,dk,hx',hy',le⟩ := ex X hx.1 Y hy.1 i diff
  obtain ⟨x,xt⟩ := gain_bound ne.symm nonneg rx (cap k)
  obtain ⟨y,yt⟩ := gain_bound ne.symm nonneg ry (cap k)
  have a₁ : F (flip X i k) + bonus P b a (flip X i k) ≤ F X + bonus P b a X := hx.2 _ hx'
  have a₂ : F (flip Y i k) + bonus P b a (flip Y i k) ≤ F Y + bonus P b a Y := hy.2 _ hy'
  have bx : bonus P b a (flip X i k) = bonus P b a X := by linarith
  have by' : bonus P b a (flip Y i k) = bonus P b a Y := by linarith
  have fx : F (flip X i k) = F X := by linarith
  have fy : F (flip Y i k) = F Y := by linarith
  refine ⟨k,ne.symm,dk,(xt bx).1,fun t hi hk ha => ⟨(xt bx).2 t hi hk ha,
    (yt by').2 t hi hk ha⟩,⟨ne.symm,hx',fun Z hz => (hx.2 Z hz).trans ?_⟩,
    ⟨ne.symm,hy',fun Z hz => (hy.2 Z hz).trans ?_⟩,fx,fy⟩
  · exact le_of_eq (congrArg₂ (· + ·) fx.symm bx.symm)
  exact le_of_eq (congrArg₂ (· + ·) fy.symm by'.symm)

end
end TriangleFree.Dual.Reorder
