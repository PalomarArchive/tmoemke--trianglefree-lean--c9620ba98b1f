-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FacePlan
public import StrongFace.FaceObserve

/-!
A mixed plan can query an integer maximizer or ask if a linear form in
the original real input is nonnegative. It has no other access to real
weights. Each batch incurs two calls to the optimizer per coordinate.
-/
@[expose] public section
namespace StrongFace

variable {m : ℕ}

inductive Mixed (m : ℕ) where
  | done (b : Z m)
  | ask (r : Z m) (k : Z m → Mixed m)
  | batch (rs : Fin m → Bool → Z m) (k : (Fin m → Bool → Z m) → Mixed m)
  | sign (r : Z m) (k : Bool → Mixed m)

def Mixed.run (O : Z m → Z m) (g : Z m → Bool) : Mixed m → Z m
  | .done b => b
  | .ask r k => (k (O r)).run O g
  | .batch rs k => (k (fun j s => O (rs j s))).run O g
  | .sign r k => (k (g r)).run O g

/-- Two counters for the actual path and a common magnitude bound
for every price, sign query and the returned objective. -/
def Mixed.Safe (O : Z m → Z m) (g : Z m → Bool) (B : ℤ) :
    Mixed m → ℕ → ℕ → Prop
  | .done b, _, _ => Bdd b B
  | .ask r k, q, t => Bdd r B ∧ 1 ≤ q ∧ (k (O r)).Safe O g B (q-1) t
  | .batch rs k, q, t =>
    (∀ j s, Bdd (rs j s) B) ∧ 2*m ≤ q ∧
      (k (fun j s => O (rs j s))).Safe O g B (q-2*m) t
  | .sign r k, q, t =>
    Bdd r B ∧ 1 ≤ t ∧ (k (g r)).Safe O g B q (t-1)

theorem Mixed.Safe.output {O : Z m → Z m} {g : Z m → Bool} {B : ℤ}
    {p : Mixed m} {q t : ℕ} (h : p.Safe O g B q t) : Bdd (p.run O g) B := by
  induction p generalizing q t with
  | done => rw [Mixed.run]; rwa [Mixed.Safe] at h
  | ask _ _ ih => rw [Mixed.Safe] at h; rw [Mixed.run]; exact ih _ h.2.2
  | batch _ _ ih => rw [Mixed.Safe] at h; rw [Mixed.run]; exact ih _ h.2.2
  | sign _ _ ih => rw [Mixed.Safe] at h; rw [Mixed.run]; exact ih _ h.2.2

namespace Mixed
variable {O : Z m → Z m} {g : Z m → Bool} {B : ℤ} {q t u : ℕ}

theorem Safe.more_signs {p : Mixed m} (h : p.Safe O g B q t) (ht : t ≤ u) :
    p.Safe O g B q u := by
  induction p generalizing q t u with
  | done => exact h
  | ask _ _ ih =>
    rw [Safe] at h ⊢
    exact ⟨h.1,h.2.1,ih _ h.2.2 ht⟩
  | batch _ _ ih =>
    rw [Safe] at h ⊢
    exact ⟨h.1,h.2.1,ih _ h.2.2 ht⟩
  | sign _ _ ih =>
    rw [Safe] at h ⊢
    exact ⟨h.1,h.2.1.trans ht,ih _ h.2.2 (Nat.sub_le_sub_right ht 1)⟩

variable {α : Type}

def follow (p : SignPlan m α) (k : α → Mixed m) : Mixed m :=
  match p with
  | .ret a => k a
  | .ask r f => .sign r fun b => follow (f b) k

theorem run_follow (O : Z m → Z m) (g : Z m → Bool) (p : SignPlan m α)
    (k : α → Mixed m) : (follow p k).run O g = (k (p.run g)).run O g := by
  induction p with
  | ret => rfl
  | ask r _ ih => exact ih (g r)

/-- Only the continuation actually selected by the observation is charged. -/
theorem safe_follow {p : SignPlan m α} {k : α → Mixed m}
    (hp : SignPlan.Safe B u p) (hk : (k (p.run g)).Safe O g B q t) :
    (follow p k).Safe O g B q (u+t) := by
  induction p generalizing u with
  | ret => exact hk.more_signs (Nat.le_add_left _ _)
  | ask r f ih =>
    rw [SignPlan.Safe, SignPlan.Valid] at hp
    rw [follow, Safe]
    have hu := hp.2.1
    refine ⟨hp.1, by omega, ?_⟩
    rw [show u+t-1 = u-1+t by omega]
    exact ih (g r) (hp.2.2 _) hk

end Mixed

/-- Compilation depends only on the integer plan and the dimension. -/
def Plan.realize : Plan m → Mixed m
  | .done b => .done b
  | .ask r k => .ask r fun a => (k a).realize
  | .batch rs k => .batch rs fun a => (k a).realize
  | .measure C k => Mixed.follow (observePlan C (scale m)) fun a => (k a).realize

private theorem measurement_eq (w : R m) (C : Mat m) :
    (observePlan C (scale m)).run (signOracle w) = ideal w C :=
  observe_spec w C (scale m)

theorem Plan.run_realize (O : Z m → Z m) (w : R m) (p : Plan m) :
    p.realize.run O (signOracle w) = p.run O (ideal w) := by
  induction p with
  | done => rfl
  | ask _ _ ih => rw [realize, Mixed.run, run]; exact ih _
  | batch _ _ ih => rw [realize, Mixed.run, run]; exact ih _
  | measure _ _ ih => rw [realize, Mixed.run_follow, measurement_eq, run]; exact ih _

variable {O : Z m → Z m} {w : R m} {p : Plan m} {q t : ℕ}

private theorem observe_price_safe {C : Mat m} (hC : ∀ i j, |C i j| ≤ reserve m m) :
    SignPlan.Safe (reserve m (m+2)) (m*((m+2)^2*(6*m+4)+4)+1)
      (observePlan C (scale m)) := by
  have hp := scale_pos m
  have hr := reserve_pos m m
  have hh := observe_safe_tight hC hp hr.le
  rw [scale_log] at hh
  apply hh.mono _ le_rfl
  exact le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by omega) hp.le) hr.le)
    (reserve_sign m)

theorem Plan.safe_realize_tight (h : p.Safe O (ideal w) (reserve m m) q t) :
    p.realize.Safe O (signOracle w) (reserve m (m+2)) q
      (t * (m*((m+2)^2*(6*m+4)+4)+1)) := by
  have hB : reserve m m ≤ reserve m (m+2) := reserve_mono (by omega)
  induction p generalizing q t with
  | done b =>
    rw [realize, Mixed.Safe]
    rw [Safe] at h
    exact fun i => (h i).trans hB
  | ask r k ih =>
    rw [realize, Mixed.Safe]
    rw [Safe] at h
    exact ⟨fun i => (h.1 i).trans hB, h.2.1, ih _ h.2.2⟩
  | batch rs k ih =>
    rw [realize, Mixed.Safe]
    rw [Safe] at h
    exact ⟨fun j s i => (h.1 j s i).trans hB, h.2.1, ih _ h.2.2⟩
  | measure C k ih =>
    rw [Safe] at h
    have ht := h.2.1
    let a := m*((m+2)^2*(6*m+4)+4)+1
    have he : t*a = a + (t-1)*a := by
      rw [Nat.add_comm, ← Nat.succ_mul, show (t-1).succ = t by omega]
    rw [realize, he]
    apply Mixed.safe_follow (observe_price_safe h.1)
    rw [measurement_eq]
    exact ih _ h.2.2

theorem Plan.safe_realize (h : p.Safe O (ideal w) (reserve m m) q t) :
    p.realize.Safe O (signOracle w) (reserve m (m+2)) q
      (t * (m*((m+2)^2*(6*m+4)+6)+1)) :=
  (Plan.safe_realize_tight h).more_signs
    (Nat.mul_le_mul_left t (Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) 1))

end StrongFace
