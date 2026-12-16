-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarTransfer

@[expose] public section

/-! A permutation of a singly colored component need only preserve one
degree sequence. A single odd internal degree excludes color reversal. -/
namespace TriangleFree.Graph.Visible

open scoped Classical
variable {α : Type*} {R : α → α → Prop} {S : Finset α}
    {P Q : α → α → Bool}

theorem count_exclusive (inc : ∀ i j, R i j → Union P Q i j)
    (ex : ∀ i j, R i j → P i j ≠ Q i j) (S : Finset α) (i : α) :
    count P R S i + count Q R S i = (S.filter (R i)).card := by
  have empty : S.filter (common P Q R i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨_,h,hp,hq⟩ := Finset.mem_filter.mp hy
    exact ex _ _ h (hp.trans hq.symm)
  exact (count_identity inc S i).trans (by rw [empty,Finset.card_empty,Nat.add_zero])

theorem count_perm (f : Equiv.Perm α) (fs : ∀ i, i ∈ S ↔ f i ∈ S)
    (fe : ∀ i j, R i j ↔ R (f i) (f j)) (P : α → α → Bool) (x : α) :
    count (fun i j => P (f i) (f j)) R S x = count P R S (f x) := by
  unfold count
  apply Finset.card_bij (fun i _ => f i)
  · intro j hj
    obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨(fs j).mp a,(fe x j).mp b,c⟩
  · intro i _ j _ he
    exact f.injective he
  · intro j hj
    obtain ⟨i,rfl⟩ := f.surjective j
    obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hj
    exact ⟨i,Finset.mem_filter.mpr ⟨(fs _).mpr a,(fe _ _).mpr b,c⟩,rfl⟩

theorem bit_exclusive {a b : Bool} (h : a ≠ b) : bit a + bit b = 1 := by
  cases a <;> cases b <;> simp [bit] at h ⊢

end TriangleFree.Graph.Visible

namespace TriangleFree.Graph
open Visible
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : Word m}

theorem ear_perm (a : G.Feasible M) (b : G.Feasible N) (A : Finset (Fin n))
    (f : Equiv.Perm (Fin n))
    (fs : ∀ i, i ∈ component (G.unionAdj M N) A ↔ f i ∈ component (G.unionAdj M N) A)
    (fe : ∀ i j, Link (G.unionAdj M N) A i j ↔ Link (G.unionAdj M N) A (f i) (f j))
    (ex : ∀ i j, Link (G.unionAdj M N) A i j → G.paint M i j ≠ G.paint N i j)
    (du : ∀ i ∈ component (G.unionAdj M N) A,
      count (G.paint M) (Link (G.unionAdj M N) A) (component (G.unionAdj M N) A) i =
      count (G.paint M) (Link (G.unionAdj M N) A) (component (G.unionAdj M N) A) (f i))
    (dm : ∃ i j, Link (G.unionAdj M N) A i j ∧ G.paint M (f i) (f j) ≠ G.paint M i j)
    (odd : ∃ i ∈ component (G.unionAdj M N) A,
      ((component (G.unionAdj M N) A).filter (Link (G.unionAdj M N) A i)).card = 3) :
    ¬ G.Rigid M N := by
  let S := component (G.unionAdj M N) A
  let E := Link (G.unionAdj M N) A
  let P := G.paint M
  let Q := G.paint N
  let U := fun i j => P (f i) (f j)
  let V := fun i j => Q (f i) (f j)
  have incl : ∀ i j, E i j → Union P Q i j := fun _ _ h => link_sub h
  have alt : ∀ i j, E i j → Union U V i j := fun i j h => incl _ _ ((fe i j).mp h)
  have other : ∀ i j, E i j → U i j ≠ V i j := fun i j h => ex _ _ ((fe i j).mp h)
  have balance := count_exclusive incl ex S
  have balance' := count_exclusive alt other S
  have hu : ∀ i ∈ S, count U E S i = count P E S i := fun i hi =>
    (count_perm f fs fe P i).trans (du i hi).symm
  have hv : ∀ i ∈ S, count V E S i = count Q E S i := by
    intro i hi
    have eq := (balance' i).trans (balance i).symm
    rw [hu i hi] at eq
    exact Nat.add_left_cancel eq
  have dn : ∃ i j, E i j ∧ U i j ≠ Q i j := by
    by_contra! h
    obtain ⟨i,hi,deg⟩ := odd
    have eq : count U E S i = count Q E S i := by
      unfold count
      congr 1
      ext j
      simp only [Finset.mem_filter]
      by_cases l : E i j
      · rw [h i j l]
      · simp [l]
    have t := (balance i).trans deg
    rw [← hu i hi,eq] at t
    omega
  exact G.ear_transfer a b A U V
    (fun i j => G.paint_symm M (f i) (f j)) (fun i j => G.paint_symm N (f i) (f j))
    (fun i j k => G.paint_safe M a (f i) (f j) (f k))
    (fun i j k => G.paint_safe N b (f i) (f j) (f k))
    (fun i j h => (bit_exclusive (other i j h)).trans (bit_exclusive (ex i j h)).symm)
    hu hv dm dn

end TriangleFree.Graph
