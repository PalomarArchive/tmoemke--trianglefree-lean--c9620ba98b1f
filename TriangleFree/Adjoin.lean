-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Propagation

@[expose] public section

/-!
Adjoin one center to the real ports. Its turns have opposite signs,
hence every integral variation at the center sums to zero. Agreement
on the new wires transfers this equation to the corresponding marks.
-/
namespace TriangleFree.Search

variable {P : Type*} {k : ℕ} {R : P → P → Prop} {Rc : Fin k → Fin k → Prop}
  {left : Fin k → P} {μ : P → P} {s : P → ℤ} {t : Fin k → ℤ}

/-- Old turns are unchanged. The center has no turns to real ports. -/
def Extend (R : P → P → Prop) (Rc : Fin k → Fin k → Prop) :
    P ⊕ Fin k → P ⊕ Fin k → Prop
  | .inl p, .inl q => R p q
  | .inr i, .inr j => Rc i j
  | _, _ => False

/-- Each new center port takes the place of a fixed point at its mark. -/
noncomputable def newMate (left : Fin k → P) (μ : P → P) : P ⊕ Fin k → P ⊕ Fin k := by
  classical
  exact Sum.elim (fun p => if h : ∃ i, left i = p then .inr h.choose else .inl (μ p))
    (fun i => .inl (left i))

@[simp] theorem newMate_center (left : Fin k → P) (μ : P → P) (i : Fin k) :
    newMate left μ (.inr i) = .inl (left i) := rfl

theorem newMate_mark (inj : Function.Injective left) (μ : P → P) (i : Fin k) :
    newMate left μ (.inl (left i)) = .inr i := by
  have h : ∃ j, left j = left i := ⟨i,rfl⟩
  simp only [newMate,Sum.elim_inl,dite_eq_left h,inj h.choose_spec]

theorem newMate_other {p : P} (off : ∀ i, p ≠ left i) (μ : P → P) :
    newMate left μ (.inl p) = .inl (μ p) := by
  have hn : ¬ ∃ i, left i = p := fun ⟨i,e⟩ => off i e.symm
  simp only [newMate,Sum.elim_inl,dite_eq_right hn]

theorem newMate_involutive (inj : Function.Injective left) (inv : Function.Involutive μ)
    (fix : ∀ i, μ (left i) = left i) : Function.Involutive (newMate left μ) := by
  rintro (p | i)
  · by_cases h : ∃ j, left j = p
    · obtain ⟨j,rfl⟩ := h
      rw [newMate_mark inj,newMate_center]
    have off (i) : p ≠ left i := fun e => h ⟨i,e.symm⟩
    have off' (i) : μ p ≠ left i := fun e => off i (inv.injective (e.trans (fix i).symm))
    rw [newMate_other off,newMate_other off',inv p]
  rw [newMate_center,newMate_mark inj]

variable [DecidableEq P]

/-- Restricting to either summand gives a variation using only that
summand's turns. No sign hypothesis is needed here. -/
theorem Variation.restrict_sum {z : P ⊕ Fin k → ℤ}
    (h : Variation (Extend R Rc) (Sum.elim s t) z) :
    Variation R s (fun p => z (.inl p)) ∧ Variation Rc t (fun i => z (.inr i)) := by
  induction h with
  | zero => exact ⟨.zero,.zero⟩
  | add _ _ u v => exact ⟨.add u.1 v.1,.add u.2 v.2⟩
  | scale c _ u => exact ⟨.scale c u.1,.scale c u.2⟩
  | @turn p q e =>
    cases p with
    | inl p =>
      cases q with
      | inr j => exact False.elim e
      | inl q =>
        change R p q at e
        constructor
        · simpa [unit,Pi.add_def,Pi.smul_def] using
            (Variation.turn (s := s) e)
        · simpa [unit,Pi.add_def,Pi.smul_def,Pi.zero_def] using
            (Variation.zero (R := Rc) (s := t))
    | inr p =>
      cases q with
      | inl j => exact False.elim e
      | inr q =>
        change Rc p q at e
        constructor
        · simpa [unit,Pi.add_def,Pi.smul_def,Pi.zero_def] using
            (Variation.zero (R := R) (s := s))
        · simpa [unit,Pi.add_def,Pi.smul_def] using
            (Variation.turn (s := t) e)

theorem Variation.sum_zero {z : Fin k → ℤ}
    (opp : ∀ i j, Rc i j → t i + t j = 0)
    (h : Variation Rc t z) : ∑ i, z i = 0 := by
  induction h with
  | zero => simp
  | @turn i j e => simpa [unit,Finset.sum_add_distrib,mul_ite] using opp i j e
  | add _ _ u v => simp [Finset.sum_add_distrib,u,v]
  | scale c _ u => simp [← Finset.mul_sum,u]

/-- The extra equation on the marks is precisely what a balanced
variation at the adjoined center supplies. -/
theorem adjoin_generic (fix : ∀ i, μ (left i) = left i)
    (opp : ∀ i j, Rc i j → t i + t j = 0)
    (gen : ∀ z, Variation R s z → (∀ p, z p = z (μ p)) →
      (∑ i, z (left i)) = 0 → ∀ p, ¬Odd (z p)) :
    Generic (Extend R Rc) (Sum.elim s t) (newMate left μ) := by
  intro z hz agree
  obtain ⟨real,center⟩ := hz.restrict_sum
  have balance (p : P) : z (.inl p) = z (.inl (μ p)) := by
    by_cases h : ∃ i, left i = p
    · obtain ⟨i,rfl⟩ := h
      rw [fix]
    have off (i) : p ≠ left i := fun e => h ⟨i,e.symm⟩
    exact (agree (.inl p)).trans (congrArg z (newMate_other off μ))
  have copy (i : Fin k) : z (.inr i) = z (.inl (left i)) := agree (.inr i)
  have total : ∑ i, z (.inl (left i)) = 0 := by
    simp only [← copy]
    exact center.sum_zero opp
  have even := gen _ real balance total
  rintro (p | i)
  · exact even p
  · rw [copy]
    exact even _

end TriangleFree.Search
