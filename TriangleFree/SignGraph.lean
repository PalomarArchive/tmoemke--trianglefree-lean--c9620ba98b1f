-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleStar
public import TriangleFree.SignMatrix

@[expose] public section

/-!
Each star has m ordinary positions, plus two separate slack positions.
The first copy is indexed by false, the second by true. Each copy of
each vertex has precisely two selected positions. No rigidity or
adjacency hypothesis is used here.
-/

namespace TriangleFree.Graph
open DoubleWord Finset

abbrev Signals (n m : ℕ) := Bool → Fin n → Fin (m + 2) → ℤ

variable {n m : ℕ} (G : Graph n m)

def slot (v : Fin n) (X : Word m) (a b : Bool) : Word (m + 2) :=
  Fin.append (fun i => decide (i ∈ G.starEdges X v))
    (fun t : Fin 2 => if t = 0 then a else b)

def DoubleWord.side (B : DoubleWord n m) (b : Bool) : Word m :=
  if b then second B else first B

def slots (B : DoubleWord n m) (b : Bool) (v : Fin n) : Word (m + 2) :=
  G.slot v (side B b) (slack₀ B v) (slack₁ B v)

@[simp] theorem slots_ordinary (B : DoubleWord n m) (b : Bool) (v : Fin n) (i : Fin m) :
    G.slots B b v (Fin.castAdd 2 i) = decide (i ∈ G.starEdges (side B b) v) := by
  simp [slots,slot]

@[simp] theorem slots_slack (B : DoubleWord n m) (b : Bool) (v : Fin n) (t : Fin 2) :
    G.slots B b v (Fin.natAdd m t) = if t = 0 then slack₀ B v else slack₁ B v := by
  simp only [slots,slot,Fin.append_right]

theorem slots_left (B : DoubleWord n m) (b : Bool) (i : Fin m) :
    G.slots B b (G.edge i).1 (Fin.castAdd 2 i) = side B b i := by
  simp

theorem slots_right (B : DoubleWord n m) (b : Bool) (i : Fin m) :
    G.slots B b (G.edge i).2 (Fin.castAdd 2 i) = side B b i := by
  simp

theorem slots_count {B : DoubleWord n m} (hB : G.DoubleFeasible B) (b : Bool) (v : Fin n) :
    ∑ i, (G.slots B b v i).toNat = 2 := by
  have count : (∑ i, (decide (i ∈ G.starEdges (side B b) v)).toNat) =
      (G.starEdges (side B b) v).card := by
    simp [Bool.toNat,starEdges]
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [slots_ordinary, slots_slack, count]
  have eq : G.degree (side B b) v + slack B v = 2 := by
    cases b
    · exact hB.tightLeft v
    · exact hB.tightRight v
  rw [← card_starEdges,slack] at eq
  cases h₀ : slack₀ B v <;> cases h₁ : slack₁ B v <;>
    norm_num [h₀,h₁,bit] at eq ⊢ <;> first | exact_mod_cast eq | (norm_cast at eq; omega)

structure incSign (M N : DoubleWord n m) (z : Signals n m) : Prop where
  active : ∀ b v i, G.slots M b v i ≠ G.slots N b v i → z b v i = 1 ∨ z b v i = -1
  off : ∀ b v i, G.slots M b v i = G.slots N b v i → z b v i = 0
  ordinary : ∀ b i, z b (G.edge i).1 (Fin.castAdd 2 i) = -z b (G.edge i).2 (Fin.castAdd 2 i)
  slack : ∀ v t, z false v (Fin.natAdd m t) = -z true v (Fin.natAdd m t)
  balance : ∀ b v, ∑ i, z b v i = 0

end TriangleFree.Graph
