-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SeparateRows
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Given a maximizing word at integral prices, either its weight supplies
a valid integer right-hand side or the scaled difference from the query
is a violated row of the strict system. Both tests use exact arithmetic. -/
namespace BitMatch.Rank
open TriangleFree TriangleFree.Strong

variable {m : ℕ}

def productDen (xs : List ℚ) : ℕ := (xs.map Rat.den).prod

def toRow (xs : List ℚ) (w : List Bool) : List ℤ :=
  (xs.zip w).map fun z => (z.1 * (productDen xs : ℚ)).num -
    (productDen xs : ℤ) * (if z.2 then 1 else 0)

def inner (a b : List ℤ) : ℤ :=
  ((a.zip b).map fun z => z.1 * z.2).sum

def weight (p : List ℤ) (w : List Bool) : ℤ :=
  inner (w.map fun b => if b then 1 else 0) p

def judge (xs : List ℚ) (p : List ℤ) (w : List Bool) : Bool × List ℤ :=
  let a := toRow xs w
  if decide (0 < inner a p) then (true, weight p w :: p) else (false, a)

private theorem pair_lists {α β : Type} (a : Fin m → α) (b : Fin m → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun j => (a j, b j)) := by
  apply List.ext_getElem
  · simp
  · intro j h h'
    simp

theorem toRow_eq (x : Vec m) (M : Word m) :
    toRow (List.ofFn x) (List.ofFn M) = List.ofFn (row x M) := by
  simp only [toRow,pair_lists,productDen,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  rfl

private theorem inner_eq (a b : Fin m → ℤ) :
    inner (List.ofFn a) (List.ofFn b) = a ⬝ᵥ b := by
  simp only [inner,pair_lists,List.map_ofFn,List.sum_ofFn,Function.comp_def,dotProduct]

private theorem weight_eq (p : Fin m → ℤ) (M : Word m) :
    weight (List.ofFn p) (List.ofFn M) = price p M := by
  simp only [weight,List.map_ofFn,inner_eq,Function.comp_def,price]
  rfl

def intPrices (p : Fin m → ℤ) : Vec m := fun j => (p j : ℚ)

theorem value_intPrices (p : Fin m → ℤ) (M : Word m) :
    value (intPrices p) M = (price p M : ℚ) := by
  simp only [value,price,dotProduct,Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases e : M j <;> simp [bit,intPrices,incidence,e]

def QueryAnswer (F : Word m → Prop) (x : Vec m) (p : Fin m → ℤ)
    (ans : Bool × List ℤ) : Prop :=
  (∃ (q : Fin m → ℤ) (b : ℤ), ans = (true,b :: List.ofFn q) ∧
    (∀ z ∈ hull F, z ⬝ᵥ castRow q ≤ (b : ℝ)) ∧ (b : ℝ) < lift x ⬝ᵥ castRow q) ∨
  ∃ M, F M ∧ ans = (false,List.ofFn (row x M)) ∧ row x M ⬝ᵥ p ≤ 0

theorem judge_spec {F : Word m → Prop} (x : Vec m) (p : Fin m → ℤ)
    {M : Word m} (hM : F M) (best : ∀ N, F N → value (intPrices p) N ≤ value (intPrices p) M) :
    QueryAnswer F x p (judge (List.ofFn x) (List.ofFn p) (List.ofFn M)) := by
  simp only [judge,toRow_eq,inner_eq,weight_eq,decide_eq_true_eq]
  split
  · rename_i h
    refine Or.inl ⟨p,price p M,rfl,(valid _ _ _).mpr ?_,?_⟩
    · intro N hN
      rw [← price_real]
      have he := best N hN
      rw [value_intPrices,value_intPrices,Int.cast_le] at he
      exact Int.cast_le.mpr he
    · rw [price_real]
      exact (positive_iff x M p).mp h
  · rename_i h
    exact Or.inr ⟨M,hM,rfl,not_lt.mp h⟩

/-- The inequality 0 ≤ -1 is valid precisely for the empty family. -/
def emptyCut (p : List ℤ) : Bool × List ℤ := (true, -1 :: List.replicate p.length 0)

theorem emptyCut_spec {F : Word m → Prop} (x : Vec m) (p : Fin m → ℤ)
    (empty : ¬ ∃ M, F M) : QueryAnswer F x p (emptyCut (List.ofFn p)) := by
  refine Or.inl ⟨fun _ => 0,-1,?_,(valid _ _ _).mpr (fun M hM => (empty ⟨M,hM⟩).elim),?_⟩
  · simp [emptyCut,List.ofFn_const]
  · simp [castRow,dotProduct]

end BitMatch.Rank
