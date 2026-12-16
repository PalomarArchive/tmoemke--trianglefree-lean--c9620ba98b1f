-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Changes
public import TriangleFree.Round
public import TriangleFree.Rectify

@[expose] public section

/-!
Extending integral variations by a family of centers. At every center
the signed changes sum to zero. On balanced variations the real ends
therefore satisfy all the center equations simultaneously.
-/

namespace TriangleFree.Search.Layout

variable {P : Type*} (L : Layout P)

def Whole (real : (P → ℤ) → Prop) (z : P ⊕ P → ℤ) :=
  real (fun p => z (.inl p)) ∧ L.Centered (fun p => z (.inr p))

variable {real : (P → ℤ) → Prop}

theorem whole_add (add : ∀ u v, real u → real v → real (u+v)) (u v : P ⊕ P → ℤ)
    (hu : L.Whole real u) (hv : L.Whole real v) : L.Whole real (u+v) := by
  refine ⟨add _ _ hu.1 hv.1,fun g hg => ?_,fun p hp => ?_⟩
  · simp only [Pi.add_apply,Finset.sum_add_distrib,hu.2.1 g hg,hv.2.1 g hg,add_zero]
  · simp only [Pi.add_apply,hu.2.2 p hp,hv.2.2 p hp,add_zero]

theorem whole_scale (scale : ∀ (c : ℤ) u, real u → real (c • u))
    (c : ℤ) (u : P ⊕ P → ℤ) (hu : L.Whole real u) : L.Whole real (c • u) := by
  refine ⟨scale c _ hu.1,fun g hg => ?_,fun p hp => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hu.2.1 g hg,mul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,hu.2.2 p hp,mul_zero]

theorem whole_even (reg : ∀ x, real x → L.Balanced x → ∀ p, Even (x p))
    (z : P ⊕ P → ℤ) (w : L.Whole real z) (bal : ∀ p, z p = z (L.mate p)) :
    ∀ p, Even (z p) := by
  have pair (p : P) (h : L.marked p) : z (.inl p) = z (.inr p) := by
    simpa [mate,h] using bal (.inl p)
  have he : ∀ p : P, Even (z (.inl p)) := by
    apply reg _ w.1
    constructor
    · intro p
      by_cases h : L.marked p
      · rw [L.marked_fixed h]
      simpa [mate,h] using bal (.inl p)
    intro g hg
    exact (Finset.sum_congr rfl fun p hp => pair p ⟨g,hg,hp⟩).trans (w.2.1 g hg)
  rintro (p | p)
  · exact he p
  by_cases h : L.marked p
  · rw [← pair p h]
    exact he p
  rw [show z (.inr p) = 0 from w.2.2 p h]
  exact Even.zero

/-- Two center arguments are adjacent precisely when they are in the
same block and have different reference bits. -/
def turn (R : P → P → Prop) (b : P ⊕ P → Bool) : P ⊕ P → P ⊕ P → Prop
  | .inl p, .inl q => R p q
  | .inr p, .inr q => ∃ g ∈ L.groups, p ∈ g ∧ q ∈ g ∧ b (.inr p) ≠ b (.inr q)
  | _, _ => False

variable [DecidableEq P] {R : P → P → Prop} {b : P ⊕ P → Bool}

private theorem centered_pair {p q : P} {g : Finset P} (hg : g ∈ L.groups)
    (hp : p ∈ g) (hq : q ∈ g) {x y : ℤ} (zero : x + y = 0) :
    L.Centered (x • unit p + y • unit q) := by
  constructor
  · intro h hh
    by_cases same : g = h
    · subst h
      simpa [unit,Finset.sum_add_distrib,hp,hq] using zero
    have sep := Finset.disjoint_left.mp (L.apart _ hg _ hh same)
    have np : p ∉ h := sep hp
    have nq : q ∉ h := sep hq
    simp [unit,Finset.sum_add_distrib,np,nq]
  intro a ha
  have np : a ≠ p := fun e => ha ⟨g,hg,e.symm ▸ hp⟩
  have nq : a ≠ q := fun e => ha ⟨g,hg,e.symm ▸ hq⟩
  simp [unit,np,nq]

theorem whole_turn (zero : real 0)
    (piv : ∀ p q, R p q → real (CycleOdd.sgn (b (.inl p)) • unit p +
      CycleOdd.sgn (b (.inl q)) • unit q))
    (p q : P ⊕ P) (e : L.turn R b p q) :
    L.Whole real (CycleOdd.sgn (b p) • unit p + CycleOdd.sgn (b q) • unit q) := by
  cases p <;> cases q
  · constructor
    · simpa [unit,Pi.add_def,Pi.smul_def] using piv _ _ e
    simp [Centered,unit]
  · exact False.elim e
  · exact False.elim e
  · obtain ⟨g,hg,hp,hq,ne⟩ := e
    have opp := (by decide : ∀ x y : Bool, x ≠ y → CycleOdd.sgn x + CycleOdd.sgn y = 0)
      _ _ ne
    constructor
    · simpa [unit,Pi.zero_def] using zero
    simpa [unit,Pi.add_def,Pi.smul_def] using L.centered_pair hg hp hq opp

/-- A regular system of real gate variations gives a generic search
graph with every currently active center present. -/
theorem generic_turn (reg : ∀ x, real x → L.Balanced x → ∀ p, Even (x p))
    (add : ∀ u v, real u → real v → real (u+v))
    (scale : ∀ (c : ℤ) u, real u → real (c • u))
    (zero : real 0)
    (piv : ∀ p q, R p q → real (CycleOdd.sgn (b (.inl p)) • unit p +
      CycleOdd.sgn (b (.inl q)) • unit q)) :
    Generic (L.turn R b) (fun z => CycleOdd.sgn (b z)) L.mate := by
  intro z hz bal p
  have whole : L.Whole real z := by
    clear bal
    induction hz with
    | zero => exact ⟨zero,by simp [Centered]⟩
    | turn h => exact L.whole_turn zero piv _ _ h
    | add _ _ h h' => exact L.whole_add add _ _ h h'
    | scale c _ h => exact L.whole_scale scale c _ h
  exact Int.not_odd_iff_even.mpr (L.whole_even reg z whole bal p)

end TriangleFree.Search.Layout
