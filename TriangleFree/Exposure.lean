-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Shifts
public import Mathlib.Tactic.Push

@[expose] public section

/-! A failure of exchange admits prices that tie the two endpoints
and make all the potential partners at the chosen terminal worse.
We can also exclude every word outside their smallest cube face. -/
namespace TriangleFree.Exposure
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂} {X Y Z : Word m} {i j : Fin m}

def Face (X Y Z : Word m) : Prop := ∀ k, X k = Y k → X k = Z k

def signed (X : Word m) (r : Prices 𝕂 m) : Prices 𝕂 m := fun k => r k * directionSign X k

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem signed_diff (X Z : Word m) (r : Prices 𝕂 m) :
    pay (signed X r) Z - pay (signed X r) X =
      ∑ k, if X k = Z k then 0 else r k := by
  unfold pay
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  cases a : X k <;> cases b : Z k <;> simp [signed, asScalar, directionSign, a]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem signed_flip (X : Word m) (r : Prices 𝕂 m) (ne : j ≠ i) :
    pay (signed X r) (flip X i j) - pay (signed X r) X = r i + r j := by
  rw [signed_diff]
  have e (k : Fin m) : (if X k = flip X i j k then 0 else r k) =
      (if k = i then r k else 0) + (if k = j then r k else 0) := by
    by_cases a : k = i
    · subst k
      cases h : X i <;> simp [flip, ne.symm, h]
    by_cases b : k = j
    · subst k
      cases h : X j <;> simp [flip, ne, h]
    simp [flip, a, b]
  simp [e, Finset.sum_add_distrib]

/-- Setting a price to -1 in signed coordinates penalizes a departure
from the chosen endpoint. -/
def penalty (X Y : Word m) : Prices 𝕂 m :=
  signed X (fun k => if X k = Y k then -1 else 0)

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem face_penalty (h : Face X Y Z) :
    pay (penalty X Y : Prices 𝕂 m) Z = pay (penalty X Y : Prices 𝕂 m) X := by
  apply sub_eq_zero.mp
  rw [penalty, signed_diff]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : X k = Y k
  · simp [h k e]
  · simp [e]

theorem strict_penalty (h : ¬Face X Y Z) :
    pay (penalty X Y : Prices 𝕂 m) Z < pay (penalty X Y : Prices 𝕂 m) X := by
  apply sub_neg.mp
  rw [penalty, signed_diff]
  unfold Face at h
  push Not at h
  obtain ⟨i, hi, ne⟩ := h
  refine Finset.sum_neg' ?_ ⟨i, Finset.mem_univ _, by simp [← hi, ne]⟩
  intro k _
  split_ifs <;> norm_num

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem add_price (F : Word m → 𝕂) (p q : Prices 𝕂 m) (t : 𝕂) (Z : Word m) :
    adjust F (fun k => p k + t * q k) Z = adjust F p Z + t * pay q Z := by
  simp [adjust, pay, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]

/-- The two-maximizer hypothesis may be applied on any cube face. -/
theorem on_face (h : TwoMax S F) (hx : X ∈ S) (hy : Y ∈ S) (ne : X ≠ Y)
    (p : Prices 𝕂 m) (tie : adjust F p X = adjust F p Y)
    (strict : ∀ Z ∈ S, Face X Y Z → Z ≠ X → Z ≠ Y → adjust F p Z < adjust F p X) :
    dist X Y = 2 := by
  let q : Prices 𝕂 m := penalty X Y
  let cost := fun Z => (adjust F p X - adjust F p Z) / (pay q Z - pay q X)
  obtain ⟨A, _, top⟩ := S.exists_max_image cost ⟨X,hx⟩
  let t := cost A + 1
  let w := fun k => p k + t * q k
  have eq : adjust F w X = adjust F w Y := by
    have e : pay q Y = pay q X := face_penalty (fun _ a => a)
    unfold w
    rw [add_price, add_price, e, tie]
  have lose (Z) (hz : Z ∈ S) (x : Z ≠ X) (y : Z ≠ Y) : adjust F w Z < adjust F w X := by
    unfold w
    rw [add_price, add_price]
    by_cases hz' : Face X Y Z
    · have e : pay q Z = pay q X := face_penalty hz'
      rw [e]
      exact add_lt_add_left (strict _ hz hz' x y) _
    have neg : pay q Z - pay q X < 0 := sub_neg.mpr (strict_penalty hz')
    have lt : cost Z < t := (top _ hz).trans_lt (lt_add_one _)
    have hh := (div_lt_iff_of_neg neg).mp lt
    linarith
  have best (Z) (hz : Z ∈ S) : adjust F w Z ≤ adjust F w X := by
    by_cases x : Z = X
    · exact x ▸ le_rfl
    by_cases y : Z = Y
    · exact y ▸ eq.ge
    exact (lose Z hz x y).le
  apply h w X Y ne ⟨hx, best⟩ ⟨hy, fun Z hz => (best Z hz).trans eq.le⟩
  intro Z hz
  by_contra! diff
  exact (lose Z hz.1 diff.1 diff.2).not_ge (hz.2 X hx)

def support (X Y : Word m) := Finset.univ.filter (fun k => X k ≠ Y k)

@[simp] theorem mem_support (X Y : Word m) (k : Fin m) :
    k ∈ support X Y ↔ X k ≠ Y k := by simp [support]

theorem card_support (X Y : Word m) : (support X Y).card = dist X Y := by
  have h := Finset.sum_boole (R := ℕ) (fun k => X k ≠ Y k) Finset.univ
  simpa only [dist,support,Nat.cast_id, Ne, ite_not] using h.symm

/-- At each possible partner the two strict one-sided bounds are
compatible exactly because exchange fails there. -/
theorem margins (fail : ¬ ExchangeAt S F X Y i) :
    ∃ a : Prices 𝕂 m, a i = 0 ∧ ∀ j, j ≠ i → X j ≠ Y j →
      (flip X i j ∈ S → F (flip X i j) + a j < F X) ∧
      (flip Y i j ∈ S → F (flip Y i j) - a j < F Y) := by
  have one (j : Fin m) : ∃ c : 𝕂, (j = i → c = 0) ∧ (j ≠ i → X j ≠ Y j →
      (flip X i j ∈ S → F (flip X i j) + c < F X) ∧
      (flip Y i j ∈ S → F (flip Y i j) - c < F Y)) := by
    by_cases ne : j = i
    · exact ⟨0, fun _ => rfl, fun hn => (hn ne).elim⟩
    by_cases hx : flip X i j ∈ S
    · by_cases hy : flip Y i j ∈ S
      · refine ⟨(F X - F (flip X i j) + F (flip Y i j) - F Y) / 2, by simp [ne], ?_⟩
        intro _ hj
        have lt : F (flip X i j) + F (flip Y i j) < F X + F Y :=
          lt_of_not_ge fun ge => fail ⟨j, ne, hj, hx, hy, ge⟩
        constructor <;> intro _ <;> linarith
      · exact ⟨F X - F (flip X i j) - 1, by simp [ne],
          fun _ _ => ⟨fun _ => by linarith, fun h => (hy h).elim⟩⟩
    · exact ⟨F (flip Y i j) - F Y + 1, by simp [ne],
        fun _ _ => ⟨fun h => (hx h).elim, fun _ => by linarith⟩⟩
  choose a ha using one
  exact ⟨a, (ha i).1 rfl, fun j => (ha j).2⟩

/-- The extra free shift affects the tie by (d - 2)t while keeping
each two-asScalar sum a_j fixed. This works even for d = 1. -/
theorem price_witness (hi : X i ≠ Y i) (hd : dist X Y ≠ 2)
    (fail : ¬ ExchangeAt S F X Y i) :
    ∃ p : Prices 𝕂 m, adjust F p X = adjust F p Y ∧ ∀ j, j ≠ i → X j ≠ Y j →
      (flip X i j ∈ S → adjust F p (flip X i j) < adjust F p X) ∧
      (flip Y i j ∈ S → adjust F p (flip Y i j) < adjust F p Y) := by
  obtain ⟨a, ai, ha⟩ := margins fail
  let D := support X Y
  let t := (F X - F Y - ∑ k ∈ D, a k) / ((dist X Y : 𝕂) - 2)
  let r : Prices 𝕂 m := fun k => a k + t - (if k = i then 2*t else 0)
  have he : t * ((dist X Y : 𝕂) - 2) = F X - F Y - ∑ k ∈ D, a k := by
    apply div_mul_cancel₀
    exact sub_ne_zero.mpr (by exact_mod_cast hd)
  refine ⟨signed X r, ?_, ?_⟩
  · have mem : i ∈ D := (mem_support _ _ _).mpr hi
    have e : pay (signed X r) Y - pay (signed X r) X = ∑ k ∈ D, r k := by
      rw [signed_diff]
      simp [D, support, Finset.sum_filter, ite_not]
    have e' : ∑ k ∈ D, r k = (∑ k ∈ D, a k) + D.card * t - 2*t := by
      simp [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, mem]
    have card : D.card = dist X Y := card_support X Y
    rw [e', card] at e
    unfold adjust
    linarith
  · intro j ne hj
    have e := signed_flip X r ne
    have er : r i + r j = a j := by simp [r, ne, ai]; ring
    rw [er] at e
    have pair := flip_value_pair (signed X r) hi hj
    unfold adjust
    constructor
    · intro hx
      linarith [(ha j ne hj).1 hx]
    · intro hy
      linarith [(ha j ne hj).2 hy]

end TriangleFree.Exposure
