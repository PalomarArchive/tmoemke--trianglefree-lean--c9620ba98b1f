-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectData
public import TriangleFree.FilterCounts

@[expose] public section

/-! Candidate counts for the tip and component tests. Count
a full scan even on branches that may stop early. The counts measure
tested tuples, not the costs of primitive operations on finite sets. -/
namespace TriangleFree.Graph
open Finset Query
variable {n m k : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

def tipPositions (n : ℕ) : ℕ :=
  ∑ _x : Fin n, ∑ _y : Fin n, (univ : Finset (Fin n)).card

theorem tipPositions_eq (n : ℕ) : tipPositions n = n^3 := by
  simp only [tipPositions,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  ring

/-- At each covered vertex allow all three occurrences of the degree
test and all four net evaluations. For the latter, allow rebuilding the
whole doubled block at every position, for each matching entry in s. -/
def linkPositions (C : Finset (Fin n)) : ℕ :=
  if C ⊆ queries s then
    ∑ x ∈ C, ((3 * 2) * C.card +
      ∑ _p ∈ s.filter (fun p => p.1 = x),
        4 * (m + 2) * (univ : Finset (DLink n m)).card)
  else 0

def linkBudget (n m k : ℕ) := k * (6 * k + k * (4 * (m+2) * (2*m + n*2)))

theorem linkPositions_bound (C : Finset (Fin n)) (hs : s.card ≤ k) :
    linkPositions s C ≤ linkBudget n m k := by
  unfold linkPositions linkBudget
  split
  · rename_i hit
    have hc := (card_le_card hit).trans (card_image_le.trans hs)
    refine le_trans (b := ∑ _x ∈ C, (6 * k + k * (4 * (m+2) * (2*m + n*2))))
      (sum_le_sum ?_) ?_
    · intro x _
      simp only [sum_const,smul_eq_mul,card_univ,DLink,Fintype.card_sum,Fintype.card_prod,
        Fintype.card_bool,Fintype.card_fin]
      exact Nat.add_le_add (Nat.mul_le_mul_left 6 hc)
        (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hs))
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  exact Nat.zero_le _

/-- The outer triangle generation and for every seed the search
pairs and triangle scans used for link queries. -/
def groupPositions : ℕ :=
  let Y := scanN s
  (univ : Finset (Fin n × Fin n × Fin n)).card +
    ∑ A ∈ G.checkTriangles M Y,
      ((∑ j ∈ range 38, (G.checkReach M Y A j).card * (G.checkTriangles M Y).card) +
        linkPositions s (G.checkComp M Y A) * (G.checkReach M Y A 38).card)

def groupBudget (n m k : ℕ) := n^3 + n^3 * (38 * n^6 + linkBudget n m k * n^3)

theorem groupPositions_bound (hs : s.card ≤ k) : G.groupPositions M s ≤ groupBudget n m k := by
  unfold groupPositions groupBudget
  dsimp only
  refine Nat.add_le_add ?_ ?_
  · rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (by ring)
  refine le_trans (b := ∑ _A ∈ G.checkTriangles M (scanN s),
    (38 * n^6 + linkBudget n m k * n^3)) (sum_le_sum ?_) ?_
  · intro A _
    exact Nat.add_le_add (G.reach_candidates _ _ A) (Nat.mul_le_mul
      (linkPositions_bound s _ hs) ((card_le_card (G.checkReach_sub _ _ A 38)).trans
        (G.checkTriangles_card _ _)))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (G.checkTriangles_card _ _)

set_option synthInstance.maxSize 1024 in
theorem inspection_candidates (k : ℕ) :
    (∑ t ∈ filterCells n m k, (tipPositions n + G.groupPositions M t.val)) ≤
      26244^k * (n + m + 1)^(5*k) * (n^3 + groupBudget n m k) :=
  all_filterCells (fun t => tipPositions n + G.groupPositions M t) _
    (fun t ht => Nat.add_le_add (tipPositions_eq n |>.le) (G.groupPositions_bound M t ht))

end TriangleFree.Graph
