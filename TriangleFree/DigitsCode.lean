-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DigitsReply

@[expose] public section

/-! A self-delimiting binary code for exact signed rational LP data.
Each magnitude digit is preceded by a true bit, then a false bit ends
the magnitude. Digits are written least significant first. -/
namespace TriangleFree

def encodeDigits : ℕ → ℕ → List Bool
  | 0, _ => [false]
  | k+1, n => true :: decide (n % 2 = 1) :: encodeDigits k (n / 2)

def encodeNat (n : ℕ) := encodeDigits (n.log2+1) n

def decodeNat : List Bool → Option (ℕ × List Bool)
  | false :: s => some (0,s)
  | true :: b :: s => (decodeNat s).map fun p => (2 * p.1 + b.toNat,p.2)
  | _ => none

theorem encodeDigits_length (k n : ℕ) : (encodeDigits k n).length = 2*k+1 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [encodeDigits,List.length_cons,List.length_cons,ih]
    omega

theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2*(n.log2+1)+1 :=
  encodeDigits_length _ _

theorem decodeDigits_append (k n : ℕ) (s : List Bool) (h : n < 2 ^ k) :
    decodeNat (encodeDigits k n ++ s) = some (n,s) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    rfl
  | succ k ih =>
    rw [pow_succ] at h
    have low : 2 * (n / 2) + (decide (n % 2 = 1)).toNat = n := by
      by_cases last : n % 2 = 1 <;> simp [last] <;> omega
    rw [encodeDigits,List.cons_append,List.cons_append,decodeNat,ih _ (by omega)]
    simp only [Option.map_some,low]

theorem decodeNat_append (n : ℕ) (s : List Bool) :
    decodeNat (encodeNat n ++ s) = some (n,s) :=
  decodeDigits_append _ _ _ Nat.lt_log2_self

theorem encodeNat_append_inj {x y : ℕ} {u v : List Bool}
    (h : encodeNat x ++ u = encodeNat y ++ v) : x = y ∧ u = v := by
  simpa only [decodeNat_append,Option.some.injEq,Prod.mk.injEq] using congrArg decodeNat h

def encodeRat (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (encodeNat q.num.natAbs ++ encodeNat q.den)

def decodeRat : List Bool → Option (ℚ × List Bool)
  | [] => none
  | neg :: s => do
    let (a,t) ← decodeNat s
    let (d,u) ← decodeNat t
    if d = 0 then none
    else some ((((if neg then -(a : ℤ) else (a : ℤ)) : ℤ) : ℚ) / d, u)

theorem decodeRat_append (q : ℚ) (s : List Bool) :
    decodeRat (encodeRat q ++ s) = some (q,s) := by
  have sign : (if q.num < 0 then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) = q.num := by
    split <;> omega
  simp only [encodeRat,List.cons_append,List.append_assoc,decodeRat,decodeNat_append,
    Option.bind_eq_bind,Option.bind_some,decide_eq_true_eq,ite_eq_right q.den_pos.ne',
    sign,Rat.num_div_den]

theorem encodeRat_append_inj {x y : ℚ} {u v : List Bool}
    (h : encodeRat x ++ u = encodeRat y ++ v) : x = y ∧ u = v := by
  simpa only [decodeRat_append,Option.some.injEq,Prod.mk.injEq] using congrArg decodeRat h

theorem encodeRat_length_eq (q : ℚ) : (encodeRat q).length = 2 * ratBits q + 1 := by
  rw [encodeRat,List.length_cons,List.length_append,encodeNat_length,encodeNat_length,ratBits]
  omega

theorem encodeRat_length (q : ℚ) : (encodeRat q).length ≤ 3 * ratBits q := by
  rw [encodeRat_length_eq,ratBits]
  omega

end TriangleFree
