-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Lift
public import TriangleFree.Factor
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Encode both copies and two distinguishable slack edges at each vertex.
The copy edges keep their original numbers within their own blocks. -/
namespace TriangleFree.Graph

abbrev DoubleWord (n m : ℕ) := Word (m + (m + (n + n)))

variable {n m : ℕ}

namespace DoubleWord

def pack (X Y : Word m) (a b : Word n) : DoubleWord n m :=
  Fin.append X (Fin.append Y (Fin.append a b))

def first (B : DoubleWord n m) : Word m :=
  B ∘ Fin.castAdd (m + (n + n))

def second (B : DoubleWord n m) : Word m :=
  B ∘ Fin.natAdd m ∘ Fin.castAdd (n + n)

def slack₀ (B : DoubleWord n m) : Word n :=
  B ∘ Fin.natAdd m ∘ Fin.natAdd m ∘ Fin.castAdd n

def slack₁ (B : DoubleWord n m) : Word n :=
  B ∘ Fin.natAdd m ∘ Fin.natAdd m ∘ Fin.natAdd n

def slack (B : DoubleWord n m) (v : Fin n) : ℚ := bit (slack₀ B v) + bit (slack₁ B v)

variable (X Y : Word m) (a b : Word n)

@[simp] theorem first_pack : first (pack X Y a b) = X := by
  funext i
  simp [first, pack]

@[simp] theorem second_pack : second (pack X Y a b) = Y := by
  funext i
  simp [second, pack]

@[simp] theorem slack₀_pack : slack₀ (pack X Y a b) = a := by
  funext i
  simp [slack₀, pack]

@[simp] theorem slack₁_pack : slack₁ (pack X Y a b) = b := by
  funext i
  simp only [slack₁, pack, Function.comp_apply, Fin.append_right]

@[simp] theorem pack_parts (B : DoubleWord n m) :
    pack (first B) (second B) (slack₀ B) (slack₁ B) = B := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · exact Fin.append_left _ _ _
  · refine Fin.addCases (fun j => ?_) (fun l => ?_) k
    · simp [pack, second]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · simp [pack, slack₀]
      · simp only [pack, slack₁, Function.comp_apply, Fin.append_right]

theorem split_iff (A B C D : DoubleWord n m) :
    Split A B C D ↔
      Split (first A) (first B) (first C) (first D) ∧
      Split (second A) (second B) (second C) (second D) ∧
      Split (slack₀ A) (slack₀ B) (slack₀ C) (slack₀ D) ∧
      Split (slack₁ A) (slack₁ B) (slack₁ C) (slack₁ D) := by
  constructor
  · exact fun h => ⟨fun i => h (Fin.castAdd _ i),
      fun i => h (Fin.natAdd m (Fin.castAdd _ i)),
      fun i => h (Fin.natAdd m (Fin.natAdd m (Fin.castAdd n i))),
      fun i => h (Fin.natAdd m (Fin.natAdd m (Fin.natAdd n i)))⟩
  · rintro ⟨h, k, a, b⟩ i
    exact Fin.addCases h (Fin.addCases k (Fin.addCases a b)) i

end DoubleWord

open DoubleWord
variable (G : Graph n m)

/-- Tight degrees at both copies, with the same two slack bits contributing
at corresponding vertices. The triangle conditions are within each copy. -/
structure DoubleFeasible (B : DoubleWord n m) : Prop where
  left : G.Feasible (first B)
  right : G.Feasible (second B)
  tightLeft : ∀ v, G.degree (first B) v + slack B v = 2
  tightRight : ∀ v, G.degree (second B) v + slack B v = 2

theorem DoubleFeasible.degrees {G : Graph n m} {B : DoubleWord n m}
    (h : G.DoubleFeasible B) : G.degree (first B) = G.degree (second B) := by
  funext v
  exact add_right_cancel ((h.tightLeft v).trans (h.tightRight v).symm)

noncomputable def doubleFamily : Finset (DoubleWord n m) := by
  classical
  exact Finset.univ.filter G.DoubleFeasible

@[simp] theorem mem_doubleFamily (B : DoubleWord n m) :
    B ∈ G.doubleFamily ↔ G.DoubleFeasible B := by
  classical
  simp [doubleFamily]

/-- At degree one choose the first of the two slack edges.
Arbitrary feasible doubled words need not make this choice. -/
def double (M : Word m) : DoubleWord n m :=
  pack M M (fun v => decide (G.degree M v < 2)) (fun v => decide (G.degree M v = 0))

@[simp] theorem first_double (M : Word m) : first (G.double M) = M := by simp [double]

@[simp] theorem second_double (M : Word m) : second (G.double M) = M := by simp [double]

theorem slack_double {M : Word m} (hm : G.Feasible M) (v : Fin n) :
    G.degree M v + slack (G.double M) v = 2 := by
  obtain ⟨k, hk⟩ := G.degree_isNat M v
  have bound : k ≤ 2 := by exact_mod_cast hk ▸ hm.1 v
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> norm_num [slack, double, hk, bit]

theorem double_feasible {M : Word m} (hm : G.Feasible M) : G.DoubleFeasible (G.double M) := by
  constructor
  · simpa only [first_double] using hm
  · simpa only [second_double] using hm
  · simpa only [first_double] using G.slack_double hm
  · simpa only [second_double] using G.slack_double hm

theorem double_projection (N : Word m) :
    (∃ B ∈ G.doubleFamily, first B = N) ↔ N ∈ G.family := by
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact (G.mem_family _).mpr ((G.mem_doubleFamily _).mp hB).left
  · intro hn
    exact ⟨G.double N, (G.mem_doubleFamily _).mpr
      (G.double_feasible ((G.mem_family _).mp hn)), G.first_double N⟩

end TriangleFree.Graph
