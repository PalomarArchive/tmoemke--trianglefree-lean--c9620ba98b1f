-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectTriangles

@[expose] public section

/-! A single bounded search serves both to reject oversized components
and to recover all the links of every component that passes. -/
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

def checkComp (M N : Word m) (A : Finset (Fin n)) : Finset (Fin n) :=
  (G.checkReach M N A 38).biUnion id

def checkLink (M N : Word m) (A : Finset (Fin n)) (x y : Fin n) : Bool :=
  decide (x ≠ y ∧ ∃ B ∈ G.checkReach M N A 38, x ∈ B ∧ y ∈ B)

theorem checkComp_sub (M N : Word m) (A : Finset (Fin n)) :
    G.checkComp M N A ⊆ component (G.unionAdj M N) A := by
  classical
  intro x hx
  obtain ⟨B,hB,hx⟩ := mem_biUnion.mp hx
  exact mem_filter.mpr ⟨mem_univ _,B,G.checkReach_sound hB,hx⟩

private def pairsThrough (T : ℕ → Finset (Fin n)) (k : ℕ) :=
  (range (k+1)).biUnion fun i => (T i).powersetCard 2

/-- On a shortest route, each new triangle adds at least two fresh pairs.
Any pair occurring in nonconsecutive triangles would give a shortcut. -/
private theorem pairs_lower {R : Fin n → Fin n → Prop} {T : ℕ → Finset (Fin n)}
    {d : ℕ} (r : Route R A B d T) (min : ∀ j < d, ¬∃ U, Route R A B j U)
    (k : ℕ) (hk : k < d) : 3 + 2*k ≤ (pairsThrough T k).card := by
  have far (i j) (ij : i+1 < j) (hj : j ≤ d) : (T i ∩ T j).card ≤ 1 := by
    by_contra e
    obtain ⟨l,hl,u⟩ := r.skip i j ij hj (by omega)
    exact min l hl u
  induction k with
  | zero =>
    simp [pairsThrough, card_powersetCard, (r.all 0 (by omega)).1]
  | succ k ih =>
    have prev := ih (by omega)
    have size : ((T (k+1)).powersetCard 2).card = 3 := by
      rw [card_powersetCard, (r.all _ hk.le).1]
      decide
    have overlap : (T (k+1)).powersetCard 2 ∩ pairsThrough T k ⊆
        (T k ∩ T (k+1)).powersetCard 2 := by
      intro e he
      obtain ⟨hl,hr⟩ := mem_inter.mp he
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hr
      have jle := mem_range.mp hj
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hl
      have both := subset_inter (mem_powersetCard.mp h).1 sub
      rcases (Nat.le_of_lt_succ jle).eq_or_lt with rfl | lt
      · exact mem_powersetCard.mpr ⟨both,sz⟩
      · have := (card_le_card both).trans (far j (k+1) (by omega) hk.le)
        omega
    have side : (T k ∩ T (k+1)).card = 2 := by
      have lo := r.next k (by omega)
      by_contra hn
      have eq := eq_of_subset_of_card_le inter_subset_right
        (show (T (k+1)).card ≤ (T k ∩ T (k+1)).card by rw [(r.all _ hk.le).1]; omega)
      have := (r.next (k+1) hk).trans (card_le_card
        (inter_subset_inter (eq ▸ inter_subset_left) (Subset.refl (T (k+1+1)))))
      have := far k (k+1+1) (by omega) (by omega)
      omega
    have small := card_le_card overlap
    rw [card_powersetCard, side, Nat.choose_self] at small
    have add := card_union_add_card_inter ((T (k+1)).powersetCard 2) (pairsThrough T k)
    rw [pairsThrough, range_add_one, biUnion_insert]
    change 3 + 2*(k+1) ≤ ((T (k+1)).powersetCard 2 ∪ pairsThrough T k).card
    omega

/-- Thirteen vertices have only 78 pairs. If a reachable triangle were
still missing after 38 rounds then the first 39 triangles on a shortest
route to it would already supply at least 79 pairs. -/
theorem mem_checkReach (small : (G.checkComp M N A).card ≤ 13) :
    B ∈ G.checkReach M N A 38 ↔ Reach (G.unionAdj M N) A B := by
  classical
  refine ⟨G.checkReach_sound,fun h => ?_⟩
  let d := Nat.find h
  obtain ⟨T,r⟩ : ∃ T, Route (G.unionAdj M N) A B d T := Nat.find_spec h
  by_cases near : d ≤ 38
  · exact G.checkReach_route r near
  have incl : pairsThrough T 38 ⊆ (G.checkComp M N A).powersetCard 2 := by
    intro e he
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp he
    have l := mem_range.mp hi
    have step := G.checkReach_route (r.truncate i (by omega)) (show i ≤ 38 by omega)
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
    exact mem_powersetCard.mpr ⟨fun _ hx => mem_biUnion.mpr ⟨_,step,sub hx⟩,sz⟩
  have bound := (pairs_lower r (fun _ => Nat.find_min h) 38 (by omega)).trans (card_le_card incl)
  rw [card_powersetCard] at bound
  exact (show ¬ 3+2*38 ≤ Nat.choose 13 2 by decide) (bound.trans (Nat.choose_le_choose 2 small)) |>.elim

theorem checkComp_eq (small : (G.checkComp M N A).card ≤ 13) :
    G.checkComp M N A = component (G.unionAdj M N) A := by
  ext x
  simp only [checkComp,mem_biUnion,mem_checkReach G small,id,component,mem_filter,mem_univ,true_and]

theorem checkLink_eq (small : (G.checkComp M N A).card ≤ 13) :
    (fun x y => G.checkLink M N A x y = true) = Link (G.unionAdj M N) A := by
  funext x y
  simp only [checkLink,decide_eq_true_eq,mem_checkReach G small,Link]

end TriangleFree.Graph
