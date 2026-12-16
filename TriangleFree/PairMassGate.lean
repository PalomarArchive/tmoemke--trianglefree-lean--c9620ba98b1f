-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PairMass
public import TriangleFree.Dual

@[expose] public section

/-! Interpretation of the laminar pair construction as a local conic law on words.
A gate can have arbitrary arity. Its contribution to an affine objective depends
only on the singleton lengths. -/

namespace TriangleFree.PairMass
open Dual (parity)
variable {n m : ℕ}

/-- Rational indicator that the parity on a set has changed from its reference. -/
def change (S : Finset (Fin m)) (M X : Word m) : ℚ :=
  if parity S X = parity S M then 0 else 1

theorem flip_parity (S : Finset (Fin m)) (M : Word m) {i j : Fin m} (h : i ≠ j) :
    parity S (flip M i j) = parity S M +
      ((if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0)) := by
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have he (k : Fin m) : (if flip M i j k then 1 else 0 : ZMod 2) =
      (if M k then 1 else 0) + ((if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
    by_cases hk : k = i
    · subst k
      cases hi : M i <;> simp [flip, hi, h, two]
    by_cases hj : k = j
    · subst k
      cases hv : M j <;> simp [flip, hv, hk, two]
    simp [flip, hk, hj]
  simp [parity, he, Finset.sum_add_distrib]

theorem flip_total (M : Word m) {i j : Fin m} (h : i ≠ j) :
    parity Finset.univ (flip M i j) = parity Finset.univ M := by
  rw [flip_parity _ M h]
  simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem change_pair (S : Finset (Fin m)) (M : Word m) {i j : Fin m} (h : i ≠ j) :
    change S M (flip M i j) = crosses S i j := by
  unfold change crosses
  rw [flip_parity S M h]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [hi, hj, show (1 : ZMod 2) + 1 = 0 by decide]

def wordMass (M : Word m) (w : Fin m → Fin m → ℚ) (X : Word m) : ℚ :=
  ∑ i, ∑ j, if X = flip M i j then w i j else 0

theorem wordMass_nonneg (M : Word m) {w : Fin m → Fin m → ℚ} (hw : Valid w)
    (X : Word m) : 0 ≤ wordMass M w X := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split
  · exact hw.1 _ _
  · exact le_rfl

/-- No positive pair mass can be incident to a zero-length coordinate.
Consequently unused positions may stay fixed when the arities are padded. -/
theorem Valid.endpoints {w : Fin m → Fin m → ℚ} (hw : Valid w)
    {i j : Fin m} (hne : i ≠ j) (hpos : w i j ≠ 0) :
    0 < cut w {i} ∧ 0 < cut w {j} := by
  have lower (S : Finset (Fin m)) (he : crosses S i j = 1) : 0 < cut w S := by
    have nonneg (a b : Fin m) : 0 ≤ w a b * crosses S a b := by
      refine mul_nonneg (hw.1 _ _) ?_
      unfold crosses
      split <;> simp
    have outer := Finset.single_le_sum (f := fun a => ∑ b, w a b * crosses S a b)
      (fun a _ => Finset.sum_nonneg fun b _ => nonneg a b) (Finset.mem_univ i)
    have inner := Finset.single_le_sum (f := fun b => w i b * crosses S i b)
      (fun b _ => nonneg i b) (Finset.mem_univ j)
    rw [he, mul_one] at inner
    exact lt_of_lt_of_le (lt_of_le_of_ne (hw.1 i j) (Ne.symm hpos)) (inner.trans outer)
  exact ⟨lower _ (by simp [crosses, hne.symm]), lower _ (by simp [crosses, hne])⟩

theorem wordMass_support (M : Word m) {w : Fin m → Fin m → ℚ} (hw : Valid w)
    (X : Word m) (hx : wordMass M w X ≠ 0) :
    ∃ i j, i ≠ j ∧ w i j ≠ 0 ∧ X = flip M i j := by
  by_contra! h
  apply hx
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst j; simp [hw.2]
  · by_cases hw' : w i j = 0
    · simp [hw']
    · simp [h i j hij hw']

theorem wordMass_sum (M : Word m) {w : Fin m → Fin m → ℚ} (hw : Valid w)
    {D : Finset (Word m)} (hD : ∀ i j, i ≠ j → w i j ≠ 0 → flip M i j ∈ D)
    (f : Word m → ℚ) :
    ∑ X ∈ D, wordMass M w X * f X = ∑ i, ∑ j, w i j * f (flip M i j) := by
  simp only [wordMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [hw.2]
  · by_cases hw' : w i j = 0
    · simp [hw']
    · simp [ite_mul, hD i j h hw']

theorem wordMass_change (M : Word m) {w : Fin m → Fin m → ℚ} (hw : Valid w)
    {D : Finset (Word m)} (hD : ∀ i j, i ≠ j → w i j ≠ 0 → flip M i j ∈ D)
    (S : Finset (Fin m)) :
    ∑ X ∈ D, wordMass M w X * change S M X = cut w S := by
  rw [wordMass_sum M hw hD]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [hw.2]
  · rw [change_pair S M h]

theorem value_change (M X : Word m) (p : Vec m) :
    value p X - value p M = ∑ i, p i * sign M i * change {i} M X := by
  unfold value
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [change, parity, Finset.sum_singleton, sign, bit]
  cases X i <;> cases M i <;> simp

theorem affine_gain (M : Word m) {D : Finset (Word m)} {μ : Word m → ℚ}
    {l : Finset (Fin m) → ℚ}
    (hs : ∀ i, ∑ X ∈ D, μ X * change {i} M X = l {i}) (c : ℚ) (p : Vec m) :
    ∑ X ∈ D, μ X * ((c + value p X) - (c + value p M)) =
      ∑ i, p i * sign M i * l {i} := by
  simp only [add_sub_add_left_eq_sub, value_change, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hs i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- All pair flips suffice for realizing the required parity changes and the
associated gain on any affine objective at the gate. There is no normalization
condition on the total mass of changes. -/
theorem exists_affine_gate_masses {M : Word m} {D : Finset (Word m)}
    {l : Finset (Fin m) → ℚ}
    (hD : ∀ i j, i ≠ j → 0 < l {i} → 0 < l {j} → flip M i j ∈ D)
    {L : Finset (Finset (Fin m))} (hl : Laminar L)
    (hc : Lengths Finset.univ l) :
    ∃ μ : Word m → ℚ, (∀ X, 0 ≤ μ X) ∧ (∀ X, μ X ≠ 0 → X ∈ D) ∧
      (∀ S ∈ L, ∑ X ∈ D, μ X * change S M X = l S) ∧
      (∀ i, ∑ X ∈ D, μ X * change {i} M X = l {i}) ∧
      ∀ (c : ℚ) (p : Vec m), ∑ X ∈ D, μ X * ((c + value p X) - (c + value p M)) =
        ∑ i, p i * sign M i * l {i} := by
  obtain ⟨w, hw, hc', hs⟩ := exists_pair_masses hl hc
  have admissible : ∀ i j, i ≠ j → w i j ≠ 0 → flip M i j ∈ D := by
    intro i j hne hpos
    obtain ⟨hi, hj⟩ := hw.endpoints hne hpos
    rw [hs] at hi hj
    exact hD i j hne hi hj
  have sing : ∀ i, ∑ X ∈ D, wordMass M w X * change {i} M X = l {i} :=
    fun i => (wordMass_change M hw admissible {i}).trans (hs i)
  refine ⟨wordMass M w, wordMass_nonneg M hw, ?_, ?_, sing, affine_gain M sing⟩
  · intro X hX
    obtain ⟨i, j, h, hpos, rfl⟩ := wordMass_support M hw X hX
    exact admissible i j h hpos
  · exact fun S hS => (wordMass_change M hw admissible S).trans (hc' S hS)

/-- Local interface for the conic comparison lemma. It suffices that the domain
allows two-coordinate changes on positive-length terminals and that the table is
affine on its domain. -/
theorem supported_gate_law {M : Word m} {D : Finset (Word m)} (hM : M ∈ D)
    {l : Finset (Fin m) → ℚ}
    (hD : ∀ i j, i ≠ j → 0 < l {i} → 0 < l {j} → flip M i j ∈ D)
    {F : Word m → ℚ} {c : ℚ} {p : Vec m} (hF : ∀ X ∈ D, F X = c + value p X)
    {L : Finset (Finset (Fin m))} (hl : Laminar L)
    (hc : Lengths Finset.univ l) :
    ∃ μ : Word m → ℚ, (∀ X ∈ D, 0 ≤ μ X) ∧
      (∀ S ∈ L, ∑ X ∈ D, μ X * (if parity S X = parity S M then 0 else 1) = l S) ∧
      (∀ i, ∑ X ∈ D, μ X * (if parity {i} X = parity {i} M then 0 else 1) = l {i}) ∧
      ∑ i, p i * sign M i * l {i} ≤ ∑ X ∈ D, μ X * (F X - F M) := by
  obtain ⟨μ, hμ, _, cuts, singles, gain⟩ := exists_affine_gate_masses hD hl hc
  refine ⟨μ, fun X _ => hμ X, cuts, singles, ?_⟩
  rw [← gain c p]
  exact le_of_eq (Finset.sum_congr rfl fun X hx => by rw [hF X hx, hF M hM])

/-- Unpadded gate with all two-coordinate changes allowed. -/
theorem affine_gate_law {M : Word m} {D : Finset (Word m)} (hM : M ∈ D)
    (hD : ∀ i j, i ≠ j → flip M i j ∈ D)
    {F : Word m → ℚ} {c : ℚ} {p : Vec m} (hF : ∀ X ∈ D, F X = c + value p X)
    {L : Finset (Finset (Fin m))} (hl : Laminar L)
    {l : Finset (Fin m) → ℚ} (hc : Lengths Finset.univ l) :
    ∃ μ : Word m → ℚ, (∀ X ∈ D, 0 ≤ μ X) ∧
      (∀ S ∈ L, ∑ X ∈ D, μ X * (if parity S X = parity S M then 0 else 1) = l S) ∧
      (∀ i, ∑ X ∈ D, μ X * (if parity {i} X = parity {i} M then 0 else 1) = l {i}) ∧
      ∑ i, p i * sign M i * l {i} ≤ ∑ X ∈ D, μ X * (F X - F M) :=
  supported_gate_law hM (fun i j h _ _ => hD i j h) hF hl hc

section Coordinates

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- It suffices to give a maximizing coordinate for each nonzero length.
The index type may be empty if all lengths vanish. -/
theorem lengths_of_coordinates (b : ι → κ → ℚ)
    (balanced : ∀ k, ∑ i, b i k = 0)
    {l : Finset ι → ℚ} (bounds : ∀ S k, |∑ i ∈ S, b i k| ≤ l S)
    (tight : ∀ S, l S = 0 ∨ ∃ k, l S = |∑ i ∈ S, b i k|) :
    Lengths Finset.univ l := by
  have nneg (S : Finset ι) : 0 ≤ l S := by
    rcases tight S with h | ⟨k, h⟩
    · exact h.ge
    · rw [h]; exact abs_nonneg _
  have bound (S : Finset ι) {x : ℚ} (hx : 0 ≤ x)
      (hs : ∀ k, |∑ i ∈ S, b i k| ≤ x) : l S ≤ x := by
    rcases tight S with h | ⟨k, h⟩
    · exact h.le.trans hx
    · exact h.le.trans (hs k)
  refine ⟨?_, ?_, fun S _ => nneg S, ?_⟩
  · exact le_antisymm (bound ∅ le_rfl (by simp)) (nneg ∅)
  · exact le_antisymm (bound Finset.univ le_rfl (by simp [balanced])) (nneg _)
  · intro S _ T _ hd
    refine ⟨bound _ (add_nonneg (nneg _) (nneg _)) ?_,
      bound _ (add_nonneg (nneg _) (nneg _)) ?_,
      bound _ (add_nonneg (nneg _) (nneg _)) ?_⟩
    · intro k
      rw [Finset.sum_union hd]
      exact (abs_add_le _ _).trans (add_le_add (bounds S k) (bounds T k))
    · intro k
      have h := (abs_sub _ _).trans (add_le_add (bounds (S ∪ T) k) (bounds T k))
      rwa [Finset.sum_union hd, add_sub_cancel_right] at h
    · intro k
      have h := (abs_sub _ _).trans (add_le_add (bounds (S ∪ T) k) (bounds S k))
      rwa [Finset.sum_union hd, add_sub_cancel_left] at h

variable [Fintype κ]

/-- Infinity norm of a finite rational vector sum, including the convention
for the zero-dimensional space. -/
def supLength (b : ι → κ → ℚ) (S : Finset ι) : ℚ :=
  (insert 0 (Finset.univ.image fun k => |∑ i ∈ S, b i k|)).max'
    ⟨0, Finset.mem_insert_self _ _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem supLength_bound (b : ι → κ → ℚ) (S : Finset ι) (k : κ) :
    |∑ i ∈ S, b i k| ≤ supLength b S :=
  Finset.le_max' (insert 0 (Finset.univ.image fun j => |∑ i ∈ S, b i j|))
    |∑ i ∈ S, b i k| (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))

omit [Fintype ι] [DecidableEq ι] in
theorem supLength_tight (b : ι → κ → ℚ) (S : Finset ι) :
    supLength b S = 0 ∨ ∃ k, supLength b S = |∑ i ∈ S, b i k| := by
  have h : supLength b S ∈ insert 0 (Finset.univ.image fun k => |∑ i ∈ S, b i k|) :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp h with e | e
  · exact Or.inl e
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp e
    exact Or.inr ⟨k, hk.symm⟩

theorem supLength_valid (b : ι → κ → ℚ) (balanced : ∀ k, ∑ i, b i k = 0) :
    Lengths Finset.univ (supLength b) :=
  lengths_of_coordinates b balanced (supLength_bound b) (supLength_tight b)

end Coordinates


section DualInterface

variable {κ : Type*} {W : Dual.Wires n m} {b : Dual.Port n m → κ → ℚ}
    {l : Dual.Lengths n m ℚ} {S : Dual.Domain n m} {A : Dual.Assignment n m}
    {F : Dual.Table n m ℚ} {c : Fin n → ℚ} {v : Fin n}

/-- The exact local condition used in the supply hypothesis of Lemma 7. -/
def Supplied (S : Dual.Domain n m) (A : Dual.Assignment n m)
    (F : Dual.Table n m ℚ) (l : Dual.Lengths n m ℚ) (c : Fin n → ℚ) (v : Fin n) : Prop :=
  ∀ L, Dual.Compatible L → ∃ μ : Word m → ℚ,
    (∀ X ∈ S v, 0 ≤ μ X) ∧
    (∀ T ∈ L, ∑ X ∈ S v, μ X * Dual.marked T (A v) X = l v T) ∧
    (∀ i, ∑ X ∈ S v, μ X * Dual.marked {i} (A v) X = l v {i}) ∧
    c v ≤ ∑ X ∈ S v, μ X * (F v X - F v (A v))

/-- The gate only needs to allow pairs of genuine terminals. Padding is recognized
by fixed points of the wire involution. -/
structure AffineGate (W : Dual.Wires n m) (S : Dual.Domain n m) (A : Dual.Assignment n m)
    (F : Dual.Table n m ℚ) (l : Dual.Lengths n m ℚ) (c : Fin n → ℚ) (v : Fin n) : Prop where
  changes : ∀ i j, i ≠ j → W.rev (v,i) ≠ (v,i) → W.rev (v,j) ≠ (v,j) →
    flip (A v) i j ∈ S v
  score : ∃ (d : ℚ) (p : Vec m), (∀ X ∈ S v, F v X = d + value p X) ∧
    c v ≤ ∑ i, p i * sign (A v) i * l v {i}

theorem active_of_positive (rates : Dual.VectorRates W b l) {i : Fin m}
    (hi : 0 < l v {i}) : W.rev (v,i) ≠ (v,i) := by
  intro fixed
  obtain ⟨k, hk⟩ := rates.attained v {i}
  have eq := rates.anti (v,i) k
  rw [fixed] at eq
  have zero : b (v,i) k = 0 := by linarith
  rw [hk, Finset.sum_singleton, zero, abs_zero] at hi
  exact lt_irrefl _ hi

theorem AffineGate.supplied (gate : AffineGate W S A F l c v) (ha : A v ∈ S v)
    (rates : Dual.VectorRates W b l) (balanced : ∀ k, ∑ i, b (v,i) k = 0) :
    Supplied S A F l c v := by
  have hl := lengths_of_coordinates (fun i => b (v,i)) balanced
    (rates.dominates v) (fun T => Or.inr (rates.attained v T))
  obtain ⟨d, p, ht, hc⟩ := gate.score
  intro L hL
  obtain ⟨μ, hμ, cuts, singles, gain⟩ := supported_gate_law ha
    (fun i j h hi hj => gate.changes i j h (active_of_positive rates hi)
      (active_of_positive rates hj)) ht (L := L) hL hl
  exact ⟨μ, hμ, cuts, singles, hc.trans gain⟩

/-- Only the other gates require a separate family of local mass witnesses. -/
theorem supply_with_affine_gates (ha : ∀ v, A v ∈ S v)
    (rates : Dual.VectorRates W b l)
    (given : ∀ v, Supplied S A F l c v ∨
      (AffineGate W S A F l c v ∧ ∀ k, ∑ i, b (v,i) k = 0)) :
    Dual.Supply S A F l c := by
  intro v
  rcases given v with h | ⟨gate, balanced⟩
  · exact h
  · exact gate.supplied (ha v) rates balanced

end DualInterface

end TriangleFree.PairMass
