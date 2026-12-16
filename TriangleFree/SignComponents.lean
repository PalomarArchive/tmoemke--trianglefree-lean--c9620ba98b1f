-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignStar

@[expose] public section

/-!
Arbitrary partitions of the doubled edges. At every site we can prescribe
opposite net signs for any two distinct odd components containing blue
edges. This includes all the simultaneous square prescriptions whenever
the two incident new edges have singleton components.
-/
namespace TriangleFree.Graph
open Signs Finset

variable {n m : ℕ} {C : Type*} [DecidableEq C] (G : Graph n m)
    (M N : DoubleWord n m) (π : DLink n m → C)

def componentDegree (c : C) (x : DSite n) :=
  ∑ e with π e = c, G.linkDegree M N e x

theorem component_row (c : C) : Even (∑ x, G.componentDegree M N π c x) := by
  unfold componentDegree
  rw [sum_comm]
  exact sum_induction _ Even (fun _ _ => Even.add) (by decide)
    (fun e _ => G.ld_row M N e)

theorem component_col [Fintype C] (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N)
    (x : DSite n) : ∑ c, G.componentDegree M N π c x = 4 := by
  unfold componentDegree
  simp only [sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  exact G.ld_col M N hM hN x

def blueComponents (x : DSite n) : Finset C :=
  (univ.filter fun i => G.slots N x.1 x.2 i = true).image fun i => π (linkAt x.1 x.2 i)

theorem blue_small (hN : G.DoubleFeasible N) (x : DSite n) :
    (G.blueComponents N π x).card ≤ 2 := by
  apply card_image_le.trans
  have eq := G.slots_count hN x.1 x.2
  simp [Bool.toNat] at eq
  exact eq.le

def bluePair (x : DSite n) (c d : C) : Prop :=
  c ≠ d ∧ c ∈ G.blueComponents N π x ∧ d ∈ G.blueComponents N π x

theorem blue_prescription (hN : G.DoubleFeasible N) (x : DSite n) :
    Prescription (G.bluePair N π x) := by
  exact ⟨fun h => ⟨h.1.symm,h.2.2,h.2.1⟩,fun h => h.1,
    fun h k => unique_companion (G.blue_small N π hN x) h.2.1 h.2.2 k.2.2 h.1 k.1⟩

theorem component_signs [Fintype C] (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N) :
    ∃ s, Labeling (G.componentDegree M N π) (G.bluePair N π) s :=
  matrix_signs _ _ (G.component_row M N π)
    (fun x => by rw [G.component_col M N π hM hN x]; decide)
    (G.blue_prescription N π hN)

theorem singleton_odd (x : DSite n) (i : Fin (m + 2))
    (change : G.slots M x.1 x.2 i ≠ G.slots N x.1 x.2 i)
    (single : ∀ e, π e = π (linkAt x.1 x.2 i) → e = linkAt x.1 x.2 i) :
    Odd (G.componentDegree M N π (π (linkAt x.1 x.2 i)) x) := by
  unfold componentDegree
  have mem : linkAt x.1 x.2 i ∈ univ.filter (fun e => π e = π (linkAt x.1 x.2 i)) :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [sum_eq_single_of_mem _ mem]
  · exact (G.ld_odd M N x.1 x.2 i).mpr change
  · intro e he ne
    exact False.elim (ne (single e (mem_filter.mp he).2))

theorem square_signs [Fintype C] {s : C → DSite n → ℤ}
    (hs : Labeling (G.componentDegree M N π) (G.bluePair N π) s)
    (x : DSite n) (i j : Fin (m + 2))
    (hi : G.slots M x.1 x.2 i = false) (hj : G.slots M x.1 x.2 j = false)
    (ni : G.slots N x.1 x.2 i = true) (nj : G.slots N x.1 x.2 j = true)
    (diff : π (linkAt x.1 x.2 i) ≠ π (linkAt x.1 x.2 j))
    (si : ∀ e, π e = π (linkAt x.1 x.2 i) → e = linkAt x.1 x.2 i)
    (sj : ∀ e, π e = π (linkAt x.1 x.2 j) → e = linkAt x.1 x.2 j) :
    s (π (linkAt x.1 x.2 j)) x = -s (π (linkAt x.1 x.2 i)) x := by
  exact hs.force x _ _
    (G.singleton_odd M N π x i (by rw [hi,ni]; decide) si)
    (G.singleton_odd M N π x j (by rw [hj,nj]; decide) sj)
    ⟨diff,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ni⟩,rfl⟩,
      mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,nj⟩,rfl⟩⟩

end TriangleFree.Graph
