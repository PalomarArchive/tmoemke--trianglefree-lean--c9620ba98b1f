-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Query

@[expose] public section

/-!
A finite decision tree may choose its next question from the answers so far.
Its linear action appends the answers to an existing transcript, then multiplies
a function of the completed transcript by a payoff on the reported result.
Actions of any two trees commute, even before a law has been supplied.
-/
namespace TriangleFree.Query

inductive Probe (V A X : Type) where
  | done (x : X)
  | ask (v : V) (next : A → Probe V A X)

namespace Probe
variable {V A X Y : Type} {d e : ℕ}

def Within : Probe V A X → ℕ → Prop
  | .done _, _ => True
  | .ask _ _, 0 => False
  | .ask _ next, d+1 => ∀ a, (next a).Within d

theorem Within.weaken {t : Probe V A X} (h : t.Within d) (le : d ≤ e) :
    t.Within e := by
  induction t generalizing d e with
  | done _ => trivial
  | ask _ _ ih =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      cases e with
      | zero => omega
      | succ e => exact fun a => ih a (h a) (by omega)

variable [DecidableEq V] [DecidableEq A] [Fintype A]
abbrev Record (V A : Type) := Finset (V × A)

def act : Probe V A X → (X → ℚ) → (Record V A → ℚ) → Record V A → ℚ
  | .done x, f, p, s => f x * p s
  | .ask v next, f, p, s => ∑ a, (next a).act f p (insert (v,a) s)

variable (t : Probe V A X) (u : Probe V A Y)
    (f : X → ℚ) (g : Y → ℚ) (p : Record V A → ℚ) (s : Record V A)

theorem act_congr {p q : Record V A → ℚ} (bounded : t.Within d)
    (eq : ∀ z, s ⊆ z → z.card ≤ s.card + d → p z = q z) :
    t.act f p s = t.act f q s := by
  induction t generalizing d s with
  | done _ => rw [act, act, eq s Finset.Subset.rfl (by omega)]
  | ask v next ih =>
    cases d with
    | zero => exact False.elim bounded
    | succ d =>
      refine Finset.sum_congr rfl fun a _ => ih a _ (bounded a) ?_
      intro z sub sz
      have := Finset.card_insert_le (v,a) s
      exact eq z (Finset.Subset.trans (Finset.subset_insert _ _) sub) (by omega)

theorem act_add (q : Record V A → ℚ) :
    t.act f (fun z => p z + q z) s = t.act f p s + t.act f q s := by
  induction t generalizing s with
  | done _ => simp only [act, mul_add]
  | ask _ _ ih => simp only [act, ih, Finset.sum_add_distrib]

theorem act_mul (r : ℚ) : t.act f (fun z => r * p z) s = r * t.act f p s := by
  induction t generalizing s with
  | done _ => exact mul_left_comm _ _ _
  | ask _ _ ih => simp only [act, ih, Finset.mul_sum]

theorem act_neg : t.act f (fun z => -p z) s = -t.act f p s := by
  simpa only [neg_one_mul] using t.act_mul f p s (-1)

theorem act_zero : t.act f (fun _ => 0) s = 0 := by
  induction t generalizing s with
  | done _ => simp [act]
  | ask _ _ ih => simp [act, ih]

theorem act_sum {ι : Type} [Fintype ι] (q : ι → Record V A → ℚ) :
    t.act f (fun z => ∑ i, q i z) s = ∑ i, t.act f (q i) s := by
  induction t generalizing s with
  | done _ => simp only [act, Finset.mul_sum]
  | ask _ _ ih =>
    simp only [act, ih]
    rw [Finset.sum_comm]

theorem act_insert (v : V) (a : A) :
    t.act f (fun z => p (insert (v,a) z)) s = t.act f p (insert (v,a) s) := by
  induction t generalizing s with
  | done _ => rfl
  | ask _ _ ih =>
    simp only [act, ih]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.insert_comm]

theorem act_comm :
    t.act f (u.act g p) s = u.act g (t.act f p) s := by
  induction u generalizing s with
  | done _ => exact t.act_mul f p s _
  | ask v next ih =>
    change t.act f (fun z => ∑ a, (next a).act g p (insert (v,a) z)) s = _
    rw [act_sum, act]
    exact Finset.sum_congr rfl fun a _ => by rw [act_insert, ih]

def hit [DecidableEq X] (x z : X) : ℚ := if z = x then 1 else 0

theorem act_split [Fintype X] [DecidableEq X] :
    t.act f p s = ∑ x, t.act (hit x) p s * f x := by
  induction t generalizing s with
  | done _ => simp [act, hit, mul_comm]
  | ask _ _ ih =>
    rw [act]
    simp only [ih, act, Finset.sum_mul]
    rw [Finset.sum_comm]

theorem act_nonneg (bounded : t.Within d) (hf : ∀ x, 0 ≤ f x)
    (hp : ∀ z, z.card ≤ s.card + d → 0 ≤ p z) : 0 ≤ t.act f p s := by
  induction t generalizing d s with
  | done x => exact mul_nonneg (hf x) (hp s (by omega))
  | ask v _ ih =>
    cases d with
    | zero => exact False.elim bounded
    | succ d =>
      refine Finset.sum_nonneg fun a _ => ih a _ (bounded a) ?_
      intro z sz
      have := Finset.card_insert_le (v,a) s
      exact hp z (by omega)

end Probe
end TriangleFree.Query
