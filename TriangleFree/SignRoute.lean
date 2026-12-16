-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignInternal
public import TriangleFree.SignComplete

@[expose] public section

/-!
For any fixed component signs, each comparison may reorient the changes
and choose its own turns. Colors are +1 on a new incidence and -1 on a
deleted incidence. Both color and orientation reverse on every turn.
-/
namespace TriangleFree.Graph
open Signs Finset
variable {n m : ℕ} (G : Graph n m) (M N : DoubleWord n m)

def changes (x : DSite n) :=
  univ.filter fun i => G.slots M x.1 x.2 i ≠ G.slots N x.1 x.2 i

@[simp] theorem mem_changes (x : DSite n) (i : Fin (m + 2)) :
    i ∈ G.changes M N x ↔ G.ChangeAt M N x i := by
  simp [changes,ChangeAt]

def tint (x : DSite n) (i : Fin (m + 2)) : ℤ :=
  (G.slots N x.1 x.2 i).toNat - ((G.slots M x.1 x.2 i).toNat : ℤ)

theorem tint_units (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N)
    (x : DSite n) : Units (G.changes M N x) (G.tint M N x) := by
  constructor
  · intro i hi
    have ne := (G.mem_changes M N x i).mp hi
    unfold ChangeAt at ne
    unfold tint
    cases hm : G.slots M x.1 x.2 i <;> cases hn : G.slots N x.1 x.2 i <;>
      simp [hm,hn] at ne ⊢
  · have eq : ∑ i ∈ G.changes M N x, G.tint M N x i = ∑ i, G.tint M N x i := by
      refine sum_subset (subset_univ _) ?_
      intro i _ h
      simp only [mem_changes,ChangeAt,not_not] at h
      rw [tint,h,sub_self]
    rw [eq]
    unfold tint
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,G.slots_count hN,G.slots_count hM,sub_self]

theorem signal_units {z : Signals n m} (hz : G.incSign M N z)
    (x : DSite n) : Units (G.changes M N x) (z x.1 x.2) := by
  constructor
  · exact fun i hi => hz.active _ _ i ((G.mem_changes M N x i).mp hi)
  · rw [← hz.balance x.1 x.2]
    refine sum_subset (subset_univ _) ?_
    intro i _ h
    simp only [mem_changes,ChangeAt,not_not] at h
    exact hz.off _ _ _ h

abbrev TurnMap (n m : ℕ) := DSite n → Fin (m + 2) → Fin (m + 2)

structure Turns (z : Signals n m) (f : TurnMap n m)
    (R : DSite n → DLink n m → DLink n m → Prop) : Prop where
  turn : ∀ x i, G.ChangeAt M N x i → G.ChangeAt M N x (f x i) ∧ f x (f x i) = i ∧
    f x i ≠ i ∧ G.tint M N x (f x i) = -G.tint M N x i ∧ z x.1 x.2 (f x i) = -z x.1 x.2 i
  keeps : ∀ x i j, G.ChangeAt M N x i → G.ChangeAt M N x j → localTurn R x i j → f x i = j

variable {C : Type*} [Fintype C] [DecidableEq C] (π : DLink n m → C)
    (R : DSite n → DLink n m → DLink n m → Prop) {s : C → DSite n → ℤ}

theorem realize_turns (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N)
    (small : ∀ c, (univ.filter fun x => Odd (G.componentDegree M N π c x)).card ≤ 2)
    (hs : Labeling (G.componentDegree M N π) (G.bluePair N π) s)
    (hR : ∀ x, Prescription (R x)) (same : ∀ x e f, R x e f → π e = π f)
    (colors : ∀ x i j, G.ChangeAt M N x i → G.ChangeAt M N x j → localTurn R x i j →
      G.tint M N x j = -G.tint M N x i) :
    ∃ z f, G.incSign M N z ∧ componentNet π z = s ∧ G.Turns M N z f R := by
  obtain ⟨z,hz,net,opp⟩ := G.realize_nets M N π R small hs hR same
  have compatible (x : DSite n) (i : Fin (m+2)) (hi : i ∈ G.changes M N x)
      (j : Fin (m+2)) (hj : j ∈ G.changes M N x) (p : localTurn R x i j) :
      G.tint M N x j = -G.tint M N x i ∧ z x.1 x.2 j = -z x.1 x.2 i := by
    rw [mem_changes] at hi hj
    exact ⟨colors x i j hi hj p,opp x i j hi hj p⟩
  choose f good keep using fun x => (G.tint_units M N hM hN x).complete
    (G.signal_units M N hz x) (local_prescription hR x) (compatible x)
  refine ⟨z,f,hz,net,?_,?_⟩
  · intro x i hi
    simpa only [mem_changes] using good x i ((G.mem_changes _ _ _ _).mpr hi)
  · intro x i j hi hj
    exact keep x i ((G.mem_changes _ _ _ _).mpr hi) j ((G.mem_changes _ _ _ _).mpr hj)

end TriangleFree.Graph
