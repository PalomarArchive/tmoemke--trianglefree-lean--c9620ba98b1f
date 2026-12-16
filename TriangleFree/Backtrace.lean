-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdvancePosition
public import TriangleFree.Rigidity

@[expose] public section

/-!
For any maximizing original lift after further contractions, the word
at every earlier step attains the maximum in its own fiber. This also
holds when the active prices and maximizing words changed in between.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {U V : Assignment n m}

def Attains (U : Assignment n m) : Prop :=
  accepts D U ∧ ∀ v, priced K X.H X.B.π X.B.fee v (U v) = X.G v (X.B.project U v)

theorem attains_of_peak
    (peak : ∀ v, MaxWord (D v) (priced K X.H X.payment.π X.payment.fee v) (U v)) :
    X.Attains U := by
  refine ⟨fun v => (peak v).1,fun v => ?_⟩
  have eq := ((X.payment.fiber v).tight (peak v)).2.symm
  rw [X.payment.full,shift] at eq
  exact add_right_cancel eq

variable {X} {Y Z : Position W D K} {T : X.L.Round k} {r : Port n m}

theorem Attains.mem (hu : X.Attains U) : accepts X.S (X.B.project U) := by
  intro v
  rw [X.B.dom]
  exact Finset.mem_image_of_mem _ (hu.1 v)

namespace Step
variable (step : X.Step T Y r)
include step

theorem projection (U : Assignment n m) : T.project X.A (X.B.project U) = Y.B.project U := by
  unfold Stored.project
  rw [step.sites]
  rfl

theorem pull (hu : Y.Attains U) :
    X.Attains U ∧ ∀ v, X.current v (X.B.project U v) = Y.current v (Y.B.project U v) := by
  have mem : accepts X.S (X.B.project U) := by
    intro v
    rw [X.B.dom]
    exact Finset.mem_image_of_mem _ (hu.1 v)
  have both (v) : priced K X.H X.B.π X.B.fee v (U v) = X.G v (X.B.project U v) ∧
      shift X.G (X.p - Y.p) v (X.B.project U v) = Y.G v (Y.B.project U v) := by
    have low := (X.B.fiber v).bound _ (hu.1 v)
    have high : shift X.G (X.p - Y.p) v (X.B.project U v) ≤ Y.G v (Y.B.project U v) := by
      rw [← step.projection,step.stored]
      exact (T.fiber X.A X.S (shift X.G (X.p-Y.p)) v).bound _ (mem v)
    have e := hu.2 v
    rw [step.raw] at e
    have tight : shift X.G (X.p - Y.p) v (X.B.project U v) = Y.G v (Y.B.project U v) :=
      le_antisymm high (e.symm.trans_le (add_le_add_left low _))
    exact ⟨add_right_cancel (e.trans tight.symm),tight⟩
  refine ⟨⟨hu.1,fun v => (both v).1⟩,fun v => ?_⟩
  change shift X.G X.p v (X.B.project U v) = Y.G v (Y.B.project U v) +
      priceScore Y.p v (Y.B.project U v)
  rw [← (both v).2,← step.projection,Layout.Round.project,
    T.price_outside X.A Y.p step.prices.hidden]
  change shift X.G X.p v (X.B.project U v) =
    shift (shift X.G (X.p-Y.p)) Y.p v (X.B.project U v)
  rw [shift_add,sub_add_cancel]

end Step

theorem Stack.pull {i} (h : Stack Y Z i) (hu : Z.Attains U) : Y.Attains U := by
  induction h with
  | start => exact hu
  | move _ _ ih => exact ih hu
  | push _ step ih => exact ih (step.pull hu).1

/-- Only the outputs of this one gate need to coincide. Other gates,
and even the terminal maximizing assignments, may be different. -/
theorem Step.rigid (step : X.Step T Y r) {i : ℕ} (path : Stack Y Z i)
    (hu : Z.Attains U) (hv : Z.Attains V) (w : Fin n)
    (same : Y.B.project U w = Y.B.project V w)
    {j : Fin k} {a b : Fin m}
    (l : T.C.left j = .inl (w,a)) (h : T.C.right j = .inl (w,b))
    (one : Y.B.project U w a = true)
    (single : ∀ t, t ≠ j → ∀ e, T.C.left t = .inl (w,e) → Y.B.project U w e = false) :
    X.B.project U w a = X.B.project V w a ∧ X.B.project U w b = X.B.project V w b := by
  let R : Assignment n m := fun v => if v = w then V v else U v
  have ur := path.pull hu
  have vr := path.pull hv
  have rr : Y.Attains R := by
    constructor
    · intro v
      by_cases e : v = w
      · simpa only [R,ite_eq_left e] using vr.1 v
      simpa only [R,ite_eq_right e] using ur.1 v
    intro v
    by_cases e : v = w
    · simpa only [Stored.project,R,ite_eq_left e] using vr.2 v
    simpa only [Stored.project,R,ite_eq_right e] using ur.2 v
  have proj : Y.B.project U = Y.B.project R := by
    funext v
    by_cases e : v = w
    · subst v
      simpa [Stored.project,R] using same
    simp [Stored.project,R,e]
  obtain ⟨u,eu⟩ := step.pull ur
  obtain ⟨s,es⟩ := step.pull rr
  have equal : eval (X.B.project U) X.current = eval (X.B.project R) X.current :=
    Finset.sum_congr rfl fun v _ => (eu v).trans (by rw [proj,es])
  have other : ∀ t, t ≠ j → ∀ p q : Port n m, T.C.left t = .inl p → T.C.right t = .inl q →
      T.project X.A (X.B.project U) p.1 p.2 = false ∨
      (X.B.project U p.1 p.2 = X.B.project R p.1 p.2 ∧
       X.B.project U q.1 q.2 = X.B.project R q.1 q.2) := by
    intro t ne p q hp hq
    by_cases e : p.1 = w
    · left
      rw [step.projection,e]
      exact single t ne p.2 (by rw [hp,← e])
    right
    have e' : q.1 ≠ w := fun f => e ((step.allowed.gate t p q hp hq).trans f)
    simp [Stored.project,R,e,e']
  have out := T.selected_rigid step.allowed X.regular X.now.peak u.mem s.mem
    (by rw [step.projection,step.projection,proj]) equal j l h
    (by rw [step.projection]; exact one) other
  simpa [Stored.project,R] using out

end TriangleFree.Search.Position
