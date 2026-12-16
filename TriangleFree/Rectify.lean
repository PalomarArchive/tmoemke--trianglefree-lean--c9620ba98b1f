-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CycleOdd
public import TriangleFree.RestoreBackwards

@[expose] public section

/-!
Correct a preliminary integer variation on a cycle with one disagreement.
The port type can contain both real arguments and center arguments. The
variation predicate can impose a fixed value of zero and all homogeneous
equations at the centers. Each correction is an integral combination of
the actual signed turns at the visits.
-/

namespace TriangleFree.CycleOdd.Trace
open Restore

variable {P : Type*} {mate : P → P} {k : ℕ} (C : Trace mate k) (b : P → Bool)

private theorem normalize_parity (u v : Bool) {x y m : ℤ} (h : Even (x - y - m)) :
    Even (sgn u * x - sgn v * y - m) := by
  rw [Int.even_iff] at h ⊢
  cases u <;> cases v <;> simp [sgn] <;> omega

private theorem to_physical (u : Bool) (x t : ℤ) :
    x + t * sgn u = sgn u * (sgn u * x + t) := by
  cases u <;> simp [sgn,add_comm]

private theorem agreement_of_balance
    (last : ∀ i, b (C.right i) ≠ b (mate (C.right i)) ↔ i.val + 1 = k)
    {L R : Flow k} {a : ℤ} (bal : Balanced L R a) (i : Fin k) :
    sgn (b (C.right i)) * R i = sgn (b (C.left (next i))) * L (next i) := by
  have h := last i
  rw [C.wire] at h
  obtain ⟨u,h0,hk,hu⟩ := bal
  rw [(hu i).2, (hu _).1]
  by_cases e : i.val + 1 = k
  · have ne := h.mpr e
    have opposite : sgn (b (C.right i)) = -sgn (b (C.left (next i))) := by
      exact (by decide : ∀ l r : Bool, l ≠ r → sgn l = -sgn r) _ _ ne
    rw [opposite,show (next i).val = 0 by simp [next,e],e,hk,h0,neg_mul_neg]
  · have eq := not_not.mp (mt h.mp e)
    have step : (next i).val = i.val + 1 := by
      simp [next,show i.val + 1 < k by omega]
    rw [step,eq]

variable [DecidableEq P]

def pivot (i : Fin k) : P → ℤ :=
  sgn (b (C.left i)) • Search.unit (C.left i) +
    sgn (b (C.right i)) • Search.unit (C.right i)

/-- The only equation imposed on the new marks is their zero total.
Exterior changes and the parity of every pair of children are preserved. -/
theorem rectify_signed (inv : Function.Involutive mate)
    (last : ∀ i, b (C.right i) ≠ b (mate (C.right i)) ↔ i.val + 1 = k)
    (x : P → ℤ) (M : Fin k → ℤ) (vary : (P → ℤ) → Prop)
    (add : ∀ u v, vary u → vary v → vary (u+v))
    (scale : ∀ (c : ℤ) u, vary u → vary (c • u))
    (zero : vary 0) (piv : ∀ i, vary (C.pivot b i))
    (off : ∀ p, (∀ i, p ≠ C.left i ∧ p ≠ C.right i) → x p = x (mate p))
    (parity : ∀ i, Even (x (C.left i) - x (C.right i) - M i)) (total : ∑ i, M i = 0) :
    ∃ z, vary (z-x) ∧ (∀ p, z p = z (mate p)) ∧
      (∀ p, (∀ i, p ≠ C.left i ∧ p ≠ C.right i) → z p = x p) ∧
      (∀ i, Even (z (C.left i) - z (C.right i) - M i)) ∧
      ((∀ p, Even (z p)) → ∃ d : ℤ,
        (∑ i, (sgn (b (C.left i)) * x (C.left i) - sgn (b (C.right i)) * x (C.right i))) =
          4 * d) := by
  let s := fun p => sgn (b p)
  let L : Flow k := fun i => s (C.left i) * x (C.left i)
  let R : Flow k := fun i => s (C.right i) * x (C.right i)
  have hlr (i : Fin k) : Even (L i - R i - M i) :=
    normalize_parity _ _ (parity i)
  obtain ⟨a,ha⟩ := Contraction.even_defect hlr total
  obtain ⟨t,bal⟩ := (correct_iff L R a).mpr ha
  let z := x + C.combination s t
  have ext (p) (h : ∀ i, p ≠ C.left i ∧ p ≠ C.right i) : z p = x p := by
    unfold z
    rw [Pi.add_apply,
      C.outside s t (fun i => (h i).1) (fun i => (h i).2),add_zero]
  have left (i) : z (C.left i) = s (C.left i) * (L+t) i := by
    unfold z
    rw [Pi.add_apply, C.at_left]
    exact to_physical _ _ _
  have right (i) : z (C.right i) = s (C.right i) * (R+t) i := by
    unfold z
    rw [Pi.add_apply, C.at_right]
    exact to_physical _ _ _
  refine ⟨z,?_,?_,ext,?_,?_⟩
  · rw [show z - x = C.combination s t by simp [z]]
    exact Finset.sum_induction _ vary add zero fun i _ => scale _ _ (piv i)
  · have wire (i) : z (C.right i) = z (mate (C.right i)) := by
      rw [C.wire,right,left]
      exact C.agreement_of_balance b last bal i
    intro p
    by_cases h : ∃ i, p = C.right i
    · obtain ⟨i,rfl⟩ := h
      exact wire i
    by_cases h' : ∃ i, mate p = C.right i
    · obtain ⟨i,hi⟩ := h'
      have w := wire i
      rw [← hi,inv p] at w
      exact w.symm
    push Not at h h'
    have free (q) (hr : ∀ i, q ≠ C.right i) (hm : ∀ i, mate q ≠ C.right i)
        (i : Fin k) : q ≠ C.left i ∧ q ≠ C.right i := by
      refine ⟨?_, hr i⟩
      obtain ⟨j,rfl⟩ := next_surjective k i
      intro e
      apply hm j
      rw [e,← C.wire,inv]
    rw [ext p (free _ h h'),ext (mate p) (free _ h' (by rwa [inv p]))]
    exact off p (free _ h h')
  · intro i
    rw [left,right]
    apply normalize_parity
    simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using hlr i
  intro even
  change ∃ d : ℤ, defect L R = 4 * d
  by_cases pos : 0 < k
  · let i : Fin k := ⟨0,pos⟩
    obtain ⟨u,h0,_,hu⟩ := bal
    have e := even (C.left i)
    rw [left,(hu i).1,show i.val = 0 from rfl,h0] at e
    have ea : Even a := by
      unfold s at e
      cases h : b (C.left i) <;> simpa [h,sgn] using e
    obtain ⟨d,hd⟩ := ea
    exact ⟨d,by omega⟩
  have eq : k = 0 := by omega
  subst k
  exact ⟨0,by simp [defect]⟩

theorem rectify (inv : Function.Involutive mate)
    (last : ∀ i, b (C.right i) ≠ b (mate (C.right i)) ↔ i.val + 1 = k)
    (x : P → ℤ) (M : Fin k → ℤ) (vary : (P → ℤ) → Prop)
    (add : ∀ u v, vary u → vary v → vary (u+v))
    (scale : ∀ (c : ℤ) u, vary u → vary (c • u))
    (zero : vary 0) (piv : ∀ i, vary (C.pivot b i))
    (off : ∀ p, (∀ i, p ≠ C.left i ∧ p ≠ C.right i) → x p = x (mate p))
    (parity : ∀ i, Even (x (C.left i) - x (C.right i) - M i)) (total : ∑ i, M i = 0) :
    ∃ z, vary (z-x) ∧ (∀ p, z p = z (mate p)) ∧
      (∀ p, (∀ i, p ≠ C.left i ∧ p ≠ C.right i) → z p = x p) ∧
      (∀ i, Even (z (C.left i) - z (C.right i) - M i)) := by
  obtain ⟨z,w,h,e,f,_⟩ := C.rectify_signed b inv last x M vary add scale zero piv off parity total
  exact ⟨z,w,h,e,f⟩

end TriangleFree.CycleOdd.Trace
