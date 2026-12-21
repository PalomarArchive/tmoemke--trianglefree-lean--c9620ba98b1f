-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceCode

/-!
# Metered execution of the discrete controller

Values are immutable. Pair projections, array reads and sharing a value use
one instruction. Integer operations are charged individually. A sign query
or a call to the integer optimizer costs one instruction here, with the
external computation charged separately. The scale, radix and probes are
precomputed from the dimension.

The interpreter evaluates only the selected branch. A tabulation first
stores each result with its cost and charges for all its entries, even if
the continuation reads only some of them. A dot product pays for two reads,
a multiplication and an addition per entry. A masked sum pays for scanning
the mask and for reading and adding the selected entries. A matrix initializer
pays for each row and each entry.
-/

@[expose] public section

namespace StrongFace.Code

variable {m : ℕ} {A B : Type}

/-- Store the outputs of the loop and their individual execution costs. -/
def tabulateCost (f : Fin m → B × ℕ) : (Fin m → B) × ℕ :=
  let table := Array.ofFn f
  let read := fun i : Fin m =>
    table[i.val]'(by simpa only [table, Array.size_ofFn] using i.isLt)
  (fun i => (read i).1, (∑ i : Fin m, ((read i).2 + 1)) + 1)

theorem tabulateCost_eq (f : Fin m → B × ℕ) :
    tabulateCost f = (fun i => (f i).1, (∑ i, ((f i).2 + 1)) + 1) := by
  simp only [tabulateCost, Array.getElem_ofFn]

/-- Evaluate a program and charge the instructions on its executed path. -/
def meter (O : Z m → Z m) (g : Z m → Bool) : {A B : Type} → Code m A B → A → B × ℕ
  | _, _, .copy, x => (x, 1)
  | _, _, .left, x => (x.1, 1)
  | _, _, .right, x => (x.2, 1)
  | _, _, .both a b, x =>
    let u := meter O g a x
    let v := meter O g b x
    ((u.1, v.1), u.2 + v.2 + 1)
  | _, _, .seq a b, x =>
    let u := meter O g a x
    let v := meter O g b u.1
    (v.1, u.2 + v.2 + 1)
  | _, _, .branch t a b, x =>
    let u := meter O g t x
    let v := if u.1 then meter O g a x else meter O g b x
    (v.1, u.2 + v.2 + 1)
  | _, _, .byOpt t a b, x =>
    let u := meter O g t x
    let v := match u.1 with
      | none => meter O g a x
      | some y => meter O g b (x,y)
    (v.1, u.2 + v.2 + 1)
  | _, _, .putSome, x => (some x, 1)
  | _, _, .putNone, _ => (none, 1)
  | _, _, .tab a, x => tabulateCost (fun i => meter O g a (x,i))
  | _, _, .get, x => (x.1 x.2, 1)
  | _, _, .index i, _ => (i, 1)
  | _, _, .eqIx, x => (decide (x.1 = x.2), 1)
  | _, _, .bit b, _ => (b, 1)
  | _, _, .conj, x => (x.1 && x.2, 1)
  | _, _, .inv, x => (!x, 1)
  | _, _, .nilMask, _ => (∅, 1)
  | _, _, .allMask, _ => (Finset.univ, 1 + m)
  | _, _, .member, x => (decide (x.1 ∈ x.2), 1 + m)
  | _, _, .mark, x => (insert x.1 x.2, 1 + 2*m)
  | _, _, .z0, _ => (0, 1)
  | _, _, .z1, _ => (1, 1)
  | _, _, .add, x => (x.1 + x.2, 1)
  | _, _, .sub, x => (x.1 - x.2, 1)
  | _, _, .mul, x => (x.1 * x.2, 1)
  | _, _, .quot, x => (x.1 / x.2, 1)
  | _, _, .sgn, x => (x.sign, 1)
  | _, _, .neg, x => (-x, 1)
  | _, _, .lt, x => (decide (x.1 < x.2), 1)
  | _, _, .L, _ => (scale m, 1)
  | _, _, .radix, _ => ((m:ℤ)*budget m + 1, 1)
  | _, _, .probeAt, x => (probe m x.card, 1 + m)
  | _, _, .sumOn, x => (∑ i ∈ x.1, x.2 i, 1 + 2*m + 2*x.1.card)
  | _, _, .dot, x => (x.1 ⬝ᵥ x.2, 1 + 4*m)
  | _, _, .asMat, x => (Matrix.of x, 1)
  | _, _, .rows, x => (fun i => x i, 1)
  | _, _, .eye, _ => (1, 1 + m*(1 + 2*m))
  | _, _, .initCof, _ => (Cofactors.initial m, 2 + m*(1 + 2*m))
  | _, _, .fromCof, x => ((x.D,x.v), 1)
  | _, _, .toCof, x => (⟨x.1,x.2⟩, 1)
  | _, _, .ask, x => (O x, 1)
  | _, _, .sign, x => (g x, 1)

/-- A simultaneous upper bound for the cost of each primitive. -/
def primitiveCost (m : ℕ) : ℕ := 2 + 4*m + 2*(m*m)

theorem eval_cost (O : Z m → Z m) (g : Z m → Bool) (p : Code m A B) (x : A) :
    (meter O g p x).1 = eval O g p x ∧
    (meter O g p x).2 ≤ p.size * primitiveCost m := by
  have hc : 1 ≤ primitiveCost m := by unfold primitiveCost; omega
  induction p with
  | both a b ia ib =>
    obtain ⟨ea,ha⟩ := ia x
    obtain ⟨eb,hb⟩ := ib x
    simp only [meter, eval, size, ea, eb, Nat.add_mul, one_mul]
    exact ⟨True.intro, by omega⟩
  | seq a b ia ib =>
    obtain ⟨ea,ha⟩ := ia x
    obtain ⟨eb,hb⟩ := ib (eval O g a x)
    simp only [meter, eval, size, ea, eb, Nat.add_mul, one_mul]
    exact ⟨True.intro, by omega⟩
  | branch t a b it ia ib =>
    obtain ⟨et,ht⟩ := it x
    simp only [meter, eval, size, et, Nat.add_mul, one_mul]
    split
    · obtain ⟨ea,ha⟩ := ia x
      exact ⟨ea, by omega⟩
    · obtain ⟨eb,hb⟩ := ib x
      exact ⟨eb, by omega⟩
  | byOpt t a b it ia ib =>
    obtain ⟨et,ht⟩ := it x
    simp only [meter, eval, size, et, Nat.add_mul, one_mul]
    cases eval O g t x with
    | none =>
      obtain ⟨ea,ha⟩ := ia x
      exact ⟨ea, by dsimp only; omega⟩
    | some y =>
      obtain ⟨eb,hb⟩ := ib (x,y)
      exact ⟨eb, by dsimp only; omega⟩
  | tab a ia =>
    rw [meter, tabulateCost_eq, eval, size, Nat.add_mul, one_mul, Nat.mul_assoc,
      Nat.add_mul, one_mul]
    refine ⟨funext fun i => (ia (x,i)).1, Nat.add_le_add ?_ hc⟩
    calc
      _ ≤ ∑ _i : Fin m, (a.size * primitiveCost m + primitiveCost m) :=
        Finset.sum_le_sum fun i _ => Nat.add_le_add (ia (x,i)).2 hc
      _ = _ := by simp
  | sumOn =>
    have hcard : x.1.card ≤ m := by simpa using Finset.card_le_univ x.1
    rw [meter, eval]
    change _ ∧ _ ≤ 1 * primitiveCost m
    rw [one_mul]
    exact ⟨rfl, by unfold primitiveCost; omega⟩
  | eye | initCof =>
    rw [meter, eval]
    change _ ∧ _ ≤ 1 * primitiveCost m
    rw [one_mul]
    exact ⟨rfl, by unfold primitiveCost; nlinarith⟩
  | allMask | member | mark | probeAt | dot =>
    rw [meter, eval]
    change _ ∧ _ ≤ 1 * primitiveCost m
    rw [one_mul]
    exact ⟨rfl, by unfold primitiveCost; omega⟩
  | _ =>
    rw [meter, eval]
    change _ ∧ _ ≤ 1 * primitiveCost m
    rw [one_mul]
    exact ⟨rfl, hc⟩

end StrongFace.Code
