-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Probe

@[expose] public section

/-! Marginalization and reordering for two adaptive procedures.
The initial record may itself be the result of earlier queries. All laws
are unnormalized at this record, so null conditioning events are harmless. -/
namespace TriangleFree.Query.Probe

variable {V A X Y : Type} [DecidableEq V] [DecidableEq A] [Fintype A]
  {k d e : ℕ} (t : Probe V A X) (u : Probe V A Y) (L : Law V A k)
  (s : Record V A)

theorem act_unit (ht : t.Within d) (budget : s.card + d ≤ k) :
    t.act (fun _ => 1) L.mass s = L.mass s := by
  induction t generalizing d s with
  | done _ => simp [act]
  | ask v _ ih =>
    cases d with
    | zero => exact False.elim ht
    | succ d =>
      refine Eq.trans ?_ (L.step s (by omega) v)
      refine Finset.sum_congr rfl fun a _ => ih a _ (ht a) ?_
      have := Finset.card_insert_le (v,a) s
      omega

variable [DecidableEq X] [DecidableEq Y]

def weight (x : X) := t.act (hit x) L.mass s

def joint (x : X) (y : Y) := t.act (hit x) (u.act (hit y) L.mass) s

theorem joint_comm (x : X) (y : Y) : t.joint u L s x y = u.joint t L s y x :=
  t.act_comm u (hit x) (hit y) L.mass s

theorem weight_nonneg (ht : t.Within d) (budget : s.card + d ≤ k) (x : X) :
    0 ≤ t.weight L s x :=
  t.act_nonneg (hit x) L.mass s ht (fun _ => by unfold hit; split <;> norm_num)
    fun z sz => L.nonneg z (le_trans sz budget)

theorem joint_nonneg (ht : t.Within d) (hu : u.Within e) (budget : s.card + d + e ≤ k)
    (x : X) (y : Y) : 0 ≤ t.joint u L s x y :=
  t.act_nonneg (hit x) _ s ht (fun _ => by unfold hit; split <;> norm_num)
    fun z _ => u.weight_nonneg L z hu (by omega) y

theorem weight_sum [Fintype X] (ht : t.Within d) (budget : s.card + d ≤ k) :
    ∑ x, t.weight L s x = L.mass s := by
  have eq := t.act_unit L s ht budget
  rw [act_split] at eq
  simpa only [weight, mul_one] using eq

theorem joint_sum [Fintype Y] (ht : t.Within d) (hu : u.Within e)
    (budget : s.card + d + e ≤ k) (x : X) :
    ∑ y, t.joint u L s x y = t.weight L s x := by
  unfold joint weight
  rw [← act_sum]
  exact t.act_congr (hit x) s ht fun z _ _ => u.weight_sum L z hu (by omega)

theorem joint_sum_left [Fintype X] (ht : t.Within d) (hu : u.Within e)
    (budget : s.card + d + e ≤ k) (y : Y) :
    ∑ x, t.joint u L s x y = u.weight L s y := by
  simp only [joint_comm (t := t) (u := u) L s]
  exact u.joint_sum t L s hu ht (by omega) y

/-- Linear expectation of the outcome of one procedure, tested against an
answer to another procedure. -/
theorem joint_test [Fintype X] (f : X → ℚ) (y : Y) :
    u.act (hit y) (t.act f L.mass) s = ∑ x, t.joint u L s x y * f x := by
  rw [act_comm]
  exact t.act_split f _ s

theorem joint_expect [Fintype X] [Fintype Y] (ht : t.Within d) (hu : u.Within e)
    (budget : s.card + d + e ≤ k) (f : X → ℚ) :
    t.act f L.mass s = ∑ x, ∑ y, t.joint u L s x y * f x := by
  rw [act_split]
  simp only [← Finset.sum_mul, t.joint_sum u L s ht hu budget, weight]

/-- It suffices to compare payoffs on pairs of positive joint mass. -/
theorem act_le [Fintype X] [Fintype Y] (ht : t.Within d) (hu : u.Within e)
    (budget : s.card + d + e ≤ k) (f : X → ℚ) (g : Y → ℚ)
    (h : ∀ x y, 0 < t.joint u L s x y → f x ≤ g y) :
    t.act f L.mass s ≤ u.act g L.mass s := by
  rw [t.joint_expect u L s ht hu budget, u.joint_expect t L s hu ht (by omega),
    Finset.sum_comm (f := fun y x => u.joint t L s y x * g y)]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [← t.joint_comm u]
  rcases (t.joint_nonneg u L s ht hu budget x y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x y hp) hp.le

theorem act_eq [Fintype X] [Fintype Y] (ht : t.Within d) (hu : u.Within e)
    (budget : s.card + d + e ≤ k) (f : X → ℚ) (g : Y → ℚ)
    (h : ∀ x y, 0 < t.joint u L s x y → f x = g y) :
    t.act f L.mass s = u.act g L.mass s := by
  refine le_antisymm (t.act_le u L s ht hu budget f g fun x y hp => (h x y hp).le)
    (u.act_le t L s hu ht (by omega) g f ?_)
  intro y x hp
  exact (h x y (by rwa [joint_comm])).ge

end TriangleFree.Query.Probe
