-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignRank

@[expose] public section

/-!
For each crossing incidence, use the slot of the old edge of its turn.
If that edge lies outside the group, the slot has initial bit zero.
Two distinct crossings out of one group cannot use the same old edge.
-/
namespace TriangleFree.Graph
open Signs Finset
variable {n m : ℕ} (G : Graph n m) (M N : DoubleWord n m)
    (x : DSite n) (f : TurnMap n m) (g : Finset (Fin (m + 2)))

def selected := univ.filter fun i => G.slots M x.1 x.2 i = true

@[simp] theorem mem_selected (i : Fin (m+2)) :
    i ∈ G.selected M x ↔ G.slots M x.1 x.2 i = true := by simp [selected]

theorem selected_two (hM : G.DoubleFeasible M) : (G.selected M x).card = 2 := by
  have count := G.slots_count hM x.1 x.2
  simpa [selected,Bool.toNat] using count

def crossing := (G.changes M N x ∩ g).filter fun i => f x i ∉ g

theorem mem_crossing (i : Fin (m + 2)) : i ∈ G.crossing M N x f g ↔
    G.ChangeAt M N x i ∧ i ∈ g ∧ f x i ∉ g := by
  simp [crossing, and_assoc]

def redEnd (i : Fin (m + 2)) := if i ∈ G.selected M x then i else f x i

def routeSlot (i : Fin (m + 2)) := numberSlot (G.selected M x) g (G.redEnd M x f i)

variable {G M N f x g} {i j : Fin (m + 2)} {z : Signals n m}
    {R : DSite n → DLink n m → DLink n m → Prop} (ht : G.Turns M N z f R)
include ht

theorem Turns.old_flip (hi : G.ChangeAt M N x i) :
    G.slots M x.1 x.2 (f x i) ≠ G.slots M x.1 x.2 i := by
  obtain ⟨hj,_,_,inv,_⟩ := ht.turn x i hi
  unfold ChangeAt at hi hj
  unfold tint at inv
  intro eq
  rw [eq] at hj inv
  cases a : G.slots M x.1 x.2 i <;> cases b : G.slots N x.1 x.2 i <;>
    cases c : G.slots N x.1 x.2 (f x i) <;> simp [a,b,c] at hi hj inv

theorem Turns.red_mem (hi : G.ChangeAt M N x i) : G.redEnd M x f i ∈ G.selected M x := by
  rw [redEnd]
  split
  next h => exact h
  next h =>
    rw [mem_selected] at h ⊢
    have := ht.old_flip hi
    rw [Bool.eq_false_iff.mpr h] at this
    exact Bool.eq_true_of_not_eq_false this

theorem Turns.red_inj (hi : i ∈ G.crossing M N x f g) (hj : j ∈ G.crossing M N x f g)
    (eq : G.redEnd M x f i = G.redEnd M x f j) : i = j := by
  obtain ⟨ci,mi,ni⟩ := (G.mem_crossing _ _ _ _ _ i).mp hi
  obtain ⟨cj,mj,nj⟩ := (G.mem_crossing _ _ _ _ _ j).mp hj
  unfold redEnd at eq
  split at eq <;> split at eq
  · exact eq
  · exact False.elim (nj (eq ▸ mi))
  · exact False.elim (ni (eq.symm ▸ mj))
  · rw [← (ht.turn x i ci).2.1,eq,(ht.turn x j cj).2.1]

theorem Turns.slot_inj (hM : G.DoubleFeasible M) :
    Set.InjOn (G.routeSlot M x f g) (G.crossing M N x f g : Set (Fin (m+2))) := by
  intro i hi j hj eq
  exact ht.red_inj hi hj (numberSlot_inj _ _ (G.selected_two M x hM)
    (ht.red_mem ((G.mem_crossing _ _ _ _ _ i).mp hi).1)
    (ht.red_mem ((G.mem_crossing _ _ _ _ _ j).mp hj).1) eq)

theorem Turns.slot_bit (hM : G.DoubleFeasible M) (hi : i ∈ G.crossing M N x f g) :
    occupied (G.selected M x) g (G.routeSlot M x f g i) = G.slots M x.1 x.2 i := by
  obtain ⟨ci,mi,ni⟩ := (G.mem_crossing _ _ _ _ _ i).mp hi
  apply Bool.eq_iff_iff.mpr
  rw [routeSlot,numberSlot_bit _ _ (G.selected_two M x hM) (ht.red_mem ci),redEnd,← mem_selected]
  split <;> simp_all

end TriangleFree.Graph
