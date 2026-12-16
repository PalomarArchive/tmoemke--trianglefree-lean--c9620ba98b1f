-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectTriangles

@[expose] public section

/-! Eighteen rounds of triangle adjacency suffice on a short pair.
The table in a round is a subset of the original triangle table. -/
namespace TriangleFree.Graph
open Finset Visible
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {A B : Finset (Fin n)} {k : ℕ}

def reachRounds (ts : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    ℕ → Finset (Finset (Fin n))
  | 0 => ts.filter (· = A)
  | k+1 =>
    let prev := reachRounds ts A k
    ts.filter fun B => ∃ C ∈ prev, 2 ≤ (C ∩ B).card

def checkReach (M N : Word m) (A : Finset (Fin n)) (k : ℕ) :=
  reachRounds (G.checkTriangles M N) A k

theorem checkReach_sub (M N : Word m) (A : Finset (Fin n)) (k : ℕ) :
    G.checkReach M N A k ⊆ G.checkTriangles M N := by
  cases k <;> rw [checkReach,reachRounds] <;> exact filter_subset _ _

theorem checkReach_sound (h : B ∈ G.checkReach M N A k) : Reach (G.unionAdj M N) A B := by
  induction k generalizing B with
  | zero =>
    rw [checkReach,reachRounds] at h
    obtain ⟨hb,rfl⟩ := mem_filter.mp h
    exact ((G.mem_checkTriangles).mp hb).refl
  | succ k ih =>
    rw [checkReach,reachRounds] at h
    obtain ⟨hb,C,hc,adj⟩ := mem_filter.mp h
    exact (ih hc).step (G.mem_checkTriangles.mp hb) adj

theorem checkReach_mono (h : B ∈ G.checkReach M N A k) :
    B ∈ G.checkReach M N A (k+1) := by
  have hb := G.checkReach_sub M N A k h
  rw [checkReach,reachRounds]
  refine mem_filter.mpr ⟨hb,B,h,?_⟩
  rw [inter_self,(G.mem_checkTriangles.mp hb).1]
  decide

theorem checkReach_route {j : ℕ} {T : ℕ → Finset (Fin n)}
    (r : Route (G.unionAdj M N) A B j T) (hk : j ≤ k) :
    B ∈ G.checkReach M N A k := by
  induction hk with
  | step _ ih => exact G.checkReach_mono ih
  | refl =>
    induction j generalizing B with
    | zero =>
      rw [checkReach,reachRounds]
      exact mem_filter.mpr ⟨G.mem_checkTriangles.mpr (r.dst ▸ r.all 0 le_rfl),
        r.dst.symm.trans r.src⟩
    | succ j ih =>
      rw [checkReach,reachRounds]
      refine mem_filter.mpr ⟨G.mem_checkTriangles.mpr (r.dst ▸ r.all _ le_rfl),T j,
        ih (r.truncate j (by omega)),?_⟩
      rw [← r.dst]
      exact r.next j (by omega)

theorem mem_checkReach (h : G.Short M N) :
    B ∈ G.checkReach M N A 18 ↔ Reach (G.unionAdj M N) A B := by
  refine ⟨G.checkReach_sound,fun r => ?_⟩
  obtain ⟨j,hj,T,route⟩ := r.short h.stop
  exact G.checkReach_route route hj

def checkComp (M N : Word m) (A : Finset (Fin n)) : Finset (Fin n) :=
  (G.checkReach M N A 18).biUnion id

def checkLink (M N : Word m) (A : Finset (Fin n)) (x y : Fin n) : Bool :=
  decide (x ≠ y ∧ ∃ B ∈ G.checkReach M N A 18, x ∈ B ∧ y ∈ B)

theorem checkComp_eq (h : G.Short M N) (A : Finset (Fin n)) :
    G.checkComp M N A = component (G.unionAdj M N) A := by
  ext x
  simp only [checkComp,mem_biUnion,mem_checkReach G h,id,component,mem_filter,mem_univ,true_and]

theorem checkLink_eq (h : G.Short M N) (A : Finset (Fin n)) :
    (fun x y => G.checkLink M N A x y = true) = Link (G.unionAdj M N) A := by
  funext x y
  simp only [checkLink,decide_eq_true_eq,mem_checkReach G h,Link]

end TriangleFree.Graph
