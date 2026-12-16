-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FilterRigid
public import TriangleFree.FilterStar
public import TriangleFree.FilterSquare
public import TriangleFree.IndexSize

@[expose] public section

/-! Bounds on the sets of candidates used by the local tests. The sums
use one pass over the explicit column table, before any early rejection.
They count candidates, excluding the cost of each predicate evaluation. -/
namespace TriangleFree.Graph
open Finset Query
variable {n m k : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

/-- The third scan of checkSide tries triples of reported edges. -/
def sideTriples (side : Star m → Small m) : ℕ :=
  ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s,
    (side p.2).val.card * (side q.2).val.card * (side r.2).val.card

theorem sideTriples_bound (side : Star m → Small m) (hs : s.card ≤ k) :
    sideTriples s side ≤ 8 * k^3 := by
  refine le_trans (b := ∑ _p ∈ s, ∑ _q ∈ s, ∑ _r ∈ s, 2 * 2 * 2) ?_ ?_
  · exact sum_le_sum fun p _ => sum_le_sum fun q _ => sum_le_sum fun r _ =>
      Nat.mul_le_mul (Nat.mul_le_mul (side p.2).property (side q.2).property) (side r.2).property
  simp only [sum_const, smul_eq_mul]
  calc
    _ = 8 * s.card^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

/-- Positions in the active, off, slack, balance and ordinary tests.
An ordinary position here is one comparison of two ends. -/
def signPositions : ℕ :=
  ∑ _p ∈ s, (3 * 2 * (m + 2) + 2 + ∑ _q ∈ s, 2 * m)

theorem signPositions_bound (hs : s.card ≤ k) :
    signPositions s ≤ k * (6 * (m + 2) + 2 + k * (2 * m)) := by
  simp only [signPositions, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul hs (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)

/-- For each ordered pair in checkSquare, checkSingle scans the
triangle table for each of the two edges. -/
def squareTests : ℕ :=
  ∑ _p ∈ s, ∑ _i : Fin m, ∑ _j : Fin m, 2 * (G.checkTriangles M (scanN s)).card

theorem squareTests_bound (hs : s.card ≤ k) :
    G.squareTests M s ≤ k * (m * (m * (2 * n^3))) := by
  simp only [squareTests, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul hs (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (G.checkTriangles_card _ _))))

/-- Both feasibility checks in a mask trial have one loop over
ordered edge triples. -/
def splitTriples : ℕ :=
  ∑ _D ∈ (G.swappable M s).powerset, 2 * (univ : Finset (Fin m × Fin m × Fin m)).card

theorem splitTriples_bound (hs : s.card ≤ k) :
    G.splitTriples M s ≤ 2^(k*k) * (2 * m^3) := by
  simp only [splitTriples, sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (G.splitMasks_bound M s hs) (le_of_eq (by ring))

set_option synthInstance.maxSize 1024

/-- Each column labels one legality row. -/
def filterCells (n m k : ℕ) : Finset (Cell (Fin n) (Star m) k) :=
  ((Table.fin n).columns (starTable m) k).asSet

theorem filterCells_card (n m k : ℕ) :
    (filterCells n m k).card = indexedDim n m k := rfl

theorem all_filterCells (f : Finset (Fin n × Star m) → ℕ) (b : ℕ)
    (bound : ∀ t, t.card ≤ k → f t ≤ b) :
    (∑ t ∈ filterCells n m k, f t.val) ≤ 26244^k * (n + m + 1)^(5*k) * b := by
  refine le_trans (b := ∑ _t ∈ filterCells n m k, b) (sum_le_sum fun t _ => bound _ t.property) ?_
  rw [sum_const, smul_eq_mul, filterCells_card]
  exact Nat.mul_le_mul_right _ (indexedDim_poly n m k)

theorem mask_trials (k : ℕ) (hm : G.Feasible M) :
    (∑ t ∈ filterCells n m k, (G.swappable M t.val).powerset.card) ≤
      26244^k * (n+m+1)^(5*k) * 2^(4*k) :=
  all_filterCells (fun t => (G.swappable M t).powerset.card) _ (fun t => G.splitMasks_card M t hm)

theorem filter_candidates (k : ℕ) :
    (∑ t ∈ filterCells n m k, (sideTriples t.val (fun a => a.1) +
        sideTriples t.val (fun a => a.2.1) + signPositions t.val +
        G.squareTests M t.val + G.splitTriples M t.val)) ≤
      26244^k * (n+m+1)^(5*k) * (8*k^3 + 8*k^3 + k*(6*(m+2)+2+k*(2*m)) +
        k*(m*(m*(2*n^3))) + 2^(k*k)*(2*m^3)) := by
  refine all_filterCells (fun t => sideTriples t (fun a => a.1) + sideTriples t (fun a => a.2.1) +
    signPositions t + G.squareTests M t + G.splitTriples M t) _ ?_
  intro t ht
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (sideTriples_bound t _ ht) (sideTriples_bound t _ ht))
    (signPositions_bound t ht)) (G.squareTests_bound M t ht)) (G.splitTriples_bound M t ht)

end TriangleFree.Graph
