-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DualMass

@[expose] public section

/-! Section 3, Lemma 7. A single family of rows is used only after a local
construction has been supplied at each gate for every laminar family.
The coordinates of a vector need not be enumerated. The norm is specified
by domination and an attaining coordinate, as in the signed tests of §3. -/
namespace TriangleFree.Dual

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {D : Type*} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
  {F α : Table n m K} {R : Family n m} {r : Row n m}

abbrev Lengths (n m : ℕ) (K : Type*) := Fin n → Finset (Fin m) → K
def marked (T : Finset (Fin m)) (M X : Word m) : K :=
  if parity T X = parity T M then 0 else 1

structure VectorRates (W : Wires n m) (b : Port n m → D → K) (l : Lengths n m K) : Prop where
  anti : ∀ p d, b (W.rev p) d = -b p d
  dominates : ∀ v T d, |∑ i ∈ T, b (v,i) d| ≤ l v T
  attained : ∀ v T, ∃ d, l v T = |∑ i ∈ T, b (v,i) d|

variable {b : Port n m → D → K} {l : Lengths n m K}

omit [IsStrictOrderedRing K] in
theorem VectorRates.same (rates : VectorRates W b l) (p : Port n m) :
    l (W.rev p).1 {(W.rev p).2} = l p.1 {p.2} := by
  have le (q : Port n m) : l (W.rev q).1 {(W.rev q).2} ≤ l q.1 {q.2} := by
    obtain ⟨d, hd⟩ := rates.attained (W.rev q).1 {(W.rev q).2}
    rw [hd, Finset.sum_singleton, Prod.mk.eta, rates.anti, abs_neg]
    simpa only [Finset.sum_singleton, Prod.mk.eta] using rates.dominates q.1 {q.2} d
  exact le_antisymm (le p) (by simpa only [W.inv p] using le (W.rev p))

theorem VectorRates.row (rates : VectorRates W b l) (hr : IsRow W r)
    {t : Test n m} (ht : t ∈ r) :
    l t.1 t.2.1 ≤ ∑ u ∈ r.erase t, l u.1 u.2.1 := by
  obtain ⟨d, hd⟩ := rates.attained t.1 t.2.1
  let z (u : Test n m) := ∑ i ∈ u.2.1, b (u.1,i) d
  have eq : ∑ u ∈ r.erase t, z u = -(z t) := by
    rw [Finset.sum_erase_eq_sub ht, show ∑ u ∈ r, z u = 0 from
      sum_tests_cancel hr (fun p => b p d) (fun p => rates.anti p d), zero_sub]
  calc
    _ = |∑ u ∈ r.erase t, z u| := by rw [eq, abs_neg]; exact hd
    _ ≤ ∑ u ∈ r.erase t, |z u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun u _ => rates.dominates u.1 u.2.1 d

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem test_change (t : Test n m) (M X : Word m) :
    test t X - test t M =
      if result t M = 1 then -(marked t.2.1 M X : K) else marked t.2.1 M X := by
  have eq : parity t.2.1 X = parity t.2.1 M ↔ result t X = result t M :=
    (add_right_inj (bias t)).symm
  unfold marked test
  simp only [eq]
  rcases result_zero_or_one (result t X) with hx | hx <;>
    rcases result_zero_or_one (result t M) with hm | hm <;> simp only [hx, hm, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one] <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem singleton_change (i : Fin m) (M X : Word m) :
    indicator (X i) - indicator (M i) =
      if M i then -(marked {i} M X : K) else marked {i} M X := by
  simp only [marked, parity, Finset.sum_singleton, indicator]
  cases X i <;> cases M i <;> simp

def rate (S : Domain n m) (A : Assignment n m) (α : Table n m K)
    (v : Fin n) (T : Finset (Fin m)) : K :=
  ∑ X ∈ S v, α v X * marked T (A v) X

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem drift_rate (S : Domain n m) (A : Assignment n m) (α : Table n m K) (p : Port n m) :
    drift S A α p =
      if A p.1 p.2 then -rate S A α p.1 {p.2} else rate S A α p.1 {p.2} := by
  simp only [drift, change, singleton_change, mul_ite, Finset.sum_ite_irrel,
    mul_neg, Finset.sum_neg_distrib, rate]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem test_rate (S : Domain n m) (A : Assignment n m) (α : Table n m K) (t : Test n m) :
    change S A α t.1 (test t) =
      if result t (A t.1) = 1 then -rate S A α t.1 t.2.1 else rate S A α t.1 t.2.1 := by
  simp only [change, test_change, mul_ite, Finset.sum_ite_irrel, mul_neg,
    Finset.sum_neg_distrib, rate]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem gain_row (S : Domain n m) (A : Assignment n m) (α : Table n m K) (r : Row n m) :
    gain S A α (rowScore r) = ∑ t ∈ r, change S A α t.1 (test t) := by
  simp only [gain, change, rowScore, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ite_sub_ite, sub_self, mul_ite, mul_zero]
  have swap (v : Fin n) :
      ∑ X ∈ S v, ∑ t ∈ r, (if v = t.1 then α v X * (test t X - test t (A v)) else 0) =
      ∑ t ∈ r, if v = t.1 then change S A α v (test t) else 0 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, change]
  simp only [swap]
  rw [Finset.sum_comm]
  simp [change]

theorem tight_row_gain (ha : Agrees W A) (hr : IsRow W r) (rates : VectorRates W b l)
    (marks : ∀ t ∈ r, rate S A α t.1 t.2.1 = l t.1 t.2.1)
    (tight : eval A (rowScore r) = (1 : K)) :
    0 ≤ gain S A α (rowScore r) := by
  obtain ⟨t, ht, he⟩ := row_has_one hr ha
  have zero : ∑ u ∈ r.erase t, (test u (A u.1) : K) = 0 := by
    rw [Finset.sum_erase_eq_sub ht, ← eval_row, tight, test, he, ZMod.val_one, Nat.cast_one]
    simp
  have others : ∀ u ∈ r.erase t, result u (A u.1) ≠ 1 := by
    intro u hu hu'
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => show (0 : K) ≤ test a (A a.1) from Nat.cast_nonneg _)).mp zero u hu
    simp only [test, hu', ZMod.val_one, Nat.cast_one] at hz
    exact one_ne_zero hz
  have left : ∑ u ∈ r.erase t, change S A α u.1 (test u) =
      ∑ u ∈ r.erase t, l u.1 u.2.1 := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [test_rate, ite_eq_right (others u hu), marks u (Finset.mem_of_mem_erase hu)]
  rw [gain_row, ← Finset.sum_erase_add _ _ ht, left, test_rate, ite_eq_left he, marks t ht, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (rates.row hr ht)

def Compatible (L : Finset (Finset (Fin m))) : Prop :=
  ∀ T ∈ L, ∀ U ∈ L, T ⊆ U ∨ U ⊆ T ∨ Disjoint T U

def localFamily (R : Family n m) (v : Fin n) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun T => ∃ r ∈ R, ∃ t ∈ r, t.1 = v ∧ t.2.1 = T

theorem localFamily_compatible (lam : Laminar R) (v : Fin n) :
    Compatible (localFamily R v) := by
  intro T ht U hu
  obtain ⟨r, hr, t, ht', e, rfl⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨s, hs, u, hu', f, rfl⟩ := (Finset.mem_filter.mp hu).2
  exact lam r hr t ht' s hs u hu' (e.trans f.symm)

/-- Each gate can use its own masses for each laminar family of tests.
The lower bound c v and the prescribed rates are independent of this choice. -/
def Supply (S : Domain n m) (A : Assignment n m) (F : Table n m K)
    (l : Lengths n m K) (c : Fin n → K) : Prop :=
  ∀ v L, Compatible L → ∃ μ : Word m → K,
    (∀ X ∈ S v, 0 ≤ μ X) ∧
    (∀ T ∈ L, ∑ X ∈ S v, μ X * marked T (A v) X = l v T) ∧
    (∀ i, ∑ X ∈ S v, μ X * marked {i} (A v) X = l v {i}) ∧
    c v ≤ ∑ X ∈ S v, μ X * (F v X - F v (A v))

theorem moves_of_supply (ha : Agrees W A) (rows : ValidRows W R)
    (rates : VectorRates W b l) {c : Fin n → K} (given : Supply S A F l c) :
    ∃ α, Moves W S R A α ∧ ∀ v, c v ≤ change S A α v (F v) := by
  choose μ props using fun v => given v _ (localFamily_compatible rows.1 v)
  refine ⟨μ, ⟨fun v => (props v).1, ?_, ?_⟩, fun v => (props v).2.2.2⟩
  · intro p
    have single (v : Fin n) (i : Fin m) : rate S A μ v {i} = l v {i} :=
      (props v).2.2.1 i
    rw [drift_rate, drift_rate, single, single, rates.same p, ha p]
  · intro r hr
    apply tight_row_gain ha (rows.2 r hr) rates
    intro t ht
    exact (props t.1).2.1 t.2.1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, t, ht, rfl, rfl⟩)

/-- Lemma 7. Once the dual holds for arbitrarily close scores, every
family of conic local changes as in Section 3 has nonpositive total gain. -/
theorem lemma_seven (h : Approx W S F) (ha : Feasible W S A)
    (opt : ∀ B, Feasible W S B → eval B F ≤ eval A F)
    (rates : VectorRates W b l) {c : Fin n → K} (given : Supply S A F l c) :
    ∑ v, c v ≤ 0 :=
  sum_bounds_nonpos h ha opt c fun _ rows => moves_of_supply ha.2 rows rates given

end TriangleFree.Dual
