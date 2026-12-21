-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.StrictRows
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution

@[expose] public section

/-! A single strict feasibility problem suffices for arbitrary weak
inequalities. The extra coordinate is a positive common denominator.
A small Farkas certificate rules out false positives. -/
namespace RationalLP
namespace Inequality
open Matrix Finset

variable {n m : ℕ}

private theorem entry {rs : List (List ℤ)} {r : List ℤ} {z : ℤ}
    (hr : r ∈ rs) (hz : z ∈ r) : |z| ≤ (largest rs : ℤ) := by
  let xs := rs.flatten.map Int.natAbs
  have h : z.natAbs ∈ xs := List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,hr,hz⟩)
  rw [← Int.natCast_natAbs]
  apply Nat.cast_le.mpr
  change z.natAbs ≤ xs.foldl max 0
  rw [List.foldl_max_eq_max (List.ne_nil_of_mem h)]
  exact (List.le_max_of_mem h).trans (le_max_right _ _)

def raw (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ) : ISys :=
  (n,List.ofFn fun i => (List.ofFn (A i),b i))

variable (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ)

private theorem data_bound :
    (∀ i j, |(of A) i j| ≤ (weightBound (raw A b) : ℤ)) ∧
    (∀ i, |b i| ≤ (weightBound (raw A b) : ℤ)) := by
  have h (i) : b i :: List.ofFn (A i) ∈ (raw A b).2.map (fun p => p.2 :: p.1) :=
    List.mem_map_of_mem (a := (List.ofFn (A i),b i)) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact ⟨fun i j => entry (h i) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)),
    fun i => entry (h i) List.mem_cons_self⟩

def rowSet (n : ℕ) (rows : List (List ℤ)) (a : Fin n → ℤ) : Prop :=
  List.ofFn a ∈ rows

private theorem scan_spec (rows : List (List ℤ)) (well : ∀ r ∈ rows, ∃ a : Fin n → ℤ, r = List.ofFn a) :
    Strict.Replies (rowSet n rows)
      (fun l => l = [1] ∧ ∃ p, ∀ a, rowSet n rows a → 0 < a ⬝ᵥ p)
      (scan rows) := by
  intro p
  let bad := rows.filter fun r => !(decide (0 < Strict.dotRow r (List.ofFn p)))
  have mem (a : Fin n → ℤ) : List.ofFn a ∈ bad ↔ rowSet n rows a ∧ a ⬝ᵥ p ≤ 0 := by
    simp [bad,List.mem_filter,rowSet,Strict.dotRow_eq]
  unfold scan
  generalize he : rows.filter (fun r => !(decide (0 < Strict.dotRow r (List.ofFn p)))) = xs
  change bad = xs at he
  subst xs
  cases h : bad with
  | nil =>
    refine .inl ⟨[1],rfl,rfl,p,fun a ha => ?_⟩
    by_contra! hle
    have := (mem a).mpr ⟨ha,hle⟩
    simp [h] at this
  | cons r rs =>
    have hr : r ∈ bad := by simp [h]
    obtain ⟨a,rfl⟩ := well r (List.mem_filter.mp hr).1
    obtain ⟨ha,hp⟩ := (mem a).mp hr
    refine .inr ⟨a,ha,?_,hp⟩
    rfl

private theorem row_iff (z : Fin (n+1) → ℤ) :
    (∀ a, rowSet (n+1) (compile (raw A b)) a → 0 < a ⬝ᵥ z) ↔
      0 < z 0 ∧ ∀ i, (factor (raw A b) : ℤ) * (A i ⬝ᵥ (fun j => z j.succ)) <
        ((factor (raw A b) : ℤ) * b i + 1) * z 0 := by
  let C : ℤ := factor (raw A b)
  let e : Fin (n+1) → ℤ := Fin.cons 1 (fun _ => 0)
  let r (i : Fin m) : Fin (n+1) → ℤ :=
    Fin.cons (C * b i + 1) (fun j => 0 - C * A i j)
  have he : List.ofFn e = 1 :: List.replicate n 0 := by
    simp [e,List.ofFn_succ,List.ofFn_const]
  have hr (i) : List.ofFn (r i) = tilt C (List.ofFn (A i),b i) := by
    simp [r,List.ofFn_succ,tilt,List.map_ofFn,Function.comp_def]
  have char (a) : rowSet (n+1) (compile (raw A b)) a ↔ a = e ∨ ∃ i, a = r i := by
    change List.ofFn a ∈ (1 :: List.replicate n 0) ::
      (List.ofFn fun i => (List.ofFn (A i),b i)).map (tilt C) ↔ _
    simp only [← he,List.mem_cons,List.map_ofFn,Function.comp_def,List.mem_ofFn,← hr,
      List.ofFn_injective.eq_iff]
    simp [eq_comm]
  have e0 : e ⬝ᵥ z = z 0 := by simp [e,dotProduct,Fin.sum_univ_succ]
  have ri (i) : 0 < r i ⬝ᵥ z ↔ C * (A i ⬝ᵥ (fun j => z j.succ)) < (C*b i+1)*z 0 := by
    simp [r,dotProduct,Fin.sum_univ_succ,mul_assoc,← Finset.mul_sum]
  constructor
  · intro h
    exact ⟨e0 ▸ h e ((char e).mpr (.inl rfl)),fun i =>
      (ri i).mp (h _ ((char _).mpr (.inr ⟨i,rfl⟩)))⟩
  · rintro ⟨h0,h⟩ a ha
    rcases (char a).mp ha with rfl|⟨i,rfl⟩
    · exact e0.symm ▸ h0
    · exact (ri i).mpr (h i)

private theorem small (x : Fin n → ℚ) (hx : ∀ i, ∑ j, (A i j : ℚ) * x j ≤ (b i : ℚ)) :
    Strict.Small (rowSet (n+1) (compile (raw A b))) (width (raw A b)) := by
  obtain ⟨ha,hb⟩ := data_bound A b
  obtain ⟨d,p,hd,hp,td,tp⟩ := Matrix.exists_int_mulVec_le ha hb (x := x) hx
  let z : Fin (n+1) → ℤ := Fin.cons d p
  let a := raw A b
  have cap_le : ∀ i, |z i| ≤ (cap a : ℤ) := by
    intro i
    have h : ((2*n+m).factorial * (m*(weightBound a+1)^2+1)^(2*n+m)) ≤ cap a := by
      simp only [cap,a,raw,List.length_ofFn,bound]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    apply le_trans _ (Nat.cast_le.mpr h)
    simp only [Fintype.card_fin] at td tp
    cases i using Fin.cases with
    | zero => simpa [z,abs_of_pos hd] using td
    | succ i => exact tp i
  let D := largest (compile a) + 1
  refine ⟨z,D,Nat.succ_pos _,fun i => ?_,fun r hr => ⟨?_,fun j => ?_⟩⟩
  · have hh : D * cap a ≤ 2 ^ width a := (Nat.size_le.mp (le_refl (D*cap a).size)).le
    apply (mul_le_mul_of_nonneg_left (cap_le i) (Nat.cast_nonneg D)).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast Nat.factorial_pos (n+1) : (1:ℤ) ≤ (n+1).factorial))
    exact_mod_cast hh
  · apply (row_iff A b z).mpr _ r hr
    refine ⟨hd,fun i => ?_⟩
    have e : A i ⬝ᵥ p ≤ d * b i := hp i
    have g := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℤ) (factor a))
    change (factor a : ℤ) * (A i ⬝ᵥ p) < ((factor a : ℤ) * b i + 1) * d
    linarith
  · have h := entry hr (List.mem_ofFn.mpr ⟨j,rfl⟩)
    exact h.trans_lt (by unfold D a; omega)

private theorem sound (z : Fin (n+1) → ℤ)
    (hz : ∀ r, rowSet (n+1) (compile (raw A b)) r → 0 < r ⬝ᵥ z) :
    ∃ x : Fin n → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j ≤ (b i : ℚ) := by
  by_contra h
  obtain ⟨ha,hb⟩ := data_bound A b
  obtain ⟨y,hy,hyA,hyb,hyc⟩ := Matrix.exists_int_farkas_certificate (K := ℚ) ha hb h
  obtain ⟨ht,hrows⟩ := (row_iff A b z).mp hz
  let C : ℤ := factor (raw A b)
  have mass : (∑ i, y i) < C := by
    apply lt_of_le_of_lt (sum_le_sum (s := univ) (fun i _ => hyc i))
    simp only [C,factor,raw,List.length_ofFn,Fintype.card_fin,sum_const,card_univ,
      nsmul_eq_mul,← Nat.cast_mul]
    apply Nat.cast_lt.mpr
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)))
  let p := fun i : Fin n => z i.succ
  have zero : y ⬝ᵥ (of A *ᵥ p) = 0 := by rw [dotProduct_mulVec,hyA,zero_dotProduct]
  have pay : C * (y ⬝ᵥ (of A *ᵥ p)) ≤ (C * (y ⬝ᵥ b) + ∑ i, y i) * z 0 := by
    simp only [dotProduct,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hi : C * (of A *ᵥ p) i < (C*b i + 1) * z 0 := hrows i
    linarith only [mul_le_mul_of_nonneg_left hi.le (show 0 ≤ y i from hy i)]
  rw [zero,mul_zero] at pay
  have bad : y ⬝ᵥ b ≤ -1 := by omega
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have lt : C * (y ⬝ᵥ b) + ∑ i, y i < 0 := by
    linarith only [mass,mul_le_mul_of_nonneg_left bad hC]
  exact (mul_neg_of_neg_of_pos lt ht).not_ge pay

private theorem wellFormed (r) (h : r ∈ compile (raw A b)) :
    ∃ a : Fin (n+1) → ℤ, r = List.ofFn a := by
  have len : r.length = n+1 := by
    rcases List.mem_cons.mp h with rfl|hr
    · simp [raw]
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      simp [tilt]
  generalize n+1 = d at *
  subst d
  exact ⟨r.get,(List.ofFn_get _).symm⟩

end Inequality

open Inequality in
theorem idecide_spec {n m : ℕ} (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ) :
    idecide (n,List.ofFn fun i : Fin m => (List.ofFn (A i), b i)) = true ↔
      ∃ x : Fin n → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j ≤ (b i : ℚ) := by
  let a := raw A b
  change decide ((Strict.search (scan (compile a)) (n+1) (width a)).length = 1) = true ↔ _
  rcases Strict.search_spec (scan_spec _ (wellFormed A b)) (width a) with
    ⟨yes,p,hp⟩|⟨no,none⟩
  · rw [yes]
    exact iff_of_true rfl (sound A b _ hp)
  · rw [no]
    exact iff_of_false (by decide) (fun ⟨x,hx⟩ => none (small A b x hx))

end RationalLP
