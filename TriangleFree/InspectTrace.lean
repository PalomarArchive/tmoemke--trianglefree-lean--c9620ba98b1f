-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectCounts
public import TriangleFree.IndexWork
public import TriangleFree.SurveyScreen
public import TriangleFree.LpTrace

@[expose] public section

/-! A trace may rebuild the lifted matrix for every request. Count
the auxiliary cell comparisons and the screen candidates from the two
families of scans. The count excludes the costs of primitive finite-set
operations, table generation, and the LP solver. -/
namespace TriangleFree.Graph
open Finset Query Counted
variable {n m k : ℕ} (G : Graph n m)
set_option synthInstance.maxSize 1024

def filterBudget (n m k : ℕ) :=
  8*k^3 + 8*k^3 + k*(6*(m+2)+2+k*(2*m)) + k*(m*(m*(2*n^3))) + 2^(k*k)*(2*m^3)

def buildBudget (n m k : ℕ) :=
  (8*26245*26244^(2*k)) * (n+m+1)^(10*k+5) +
    26244^k * (n+m+1)^(5*k) * (filterBudget n m k + (shortBudget n + groupBudget n m k))

def buildCandidates (k : ℕ) (M : Word m) :=
  (Table.fin n).comparisons (starTable m) (G.starSpec (G.Screen M)) M k (G.accept M) +
  ((∑ t ∈ filterCells n m k, (sideTriples t.val (fun a => a.1) +
      sideTriples t.val (fun a => a.2.1) + signPositions t.val +
      G.squareTests M t.val + G.splitTriples M t.val)) +
    ∑ t ∈ filterCells n m k, (G.shortPositions M (scanN t.val) + G.groupPositions M t.val))

theorem buildCandidates_bound (M : Word m) (hk : 0 < k) :
    G.buildCandidates k M ≤ buildBudget n m k := by
  rw [buildBudget,mul_add]
  exact Nat.add_le_add (G.indexedComparisons_poly M (G.accept M) hk)
    (Nat.add_le_add (G.filter_candidates M k) (G.inspection_candidates M k))

def callCandidates (k : ℕ) : Call m → ℕ
  | .sectionLP M => G.buildCandidates k M
  | .faceLP M _ _ => G.buildCandidates k M

theorem inspection_trace (hk : 0 < k) {log : List (Call m)}
    (h : log.length ≤ (m+1)*rounds m) :
    (log.map (G.callCandidates k)).sum ≤ (m+1)*rounds m * buildBudget n m k := by
  refine le_trans (log_cost _ _ ?_) (Nat.mul_le_mul_right _ h)
  rintro (M|⟨M,_,_⟩) _ <;> exact G.buildCandidates_bound M hk

end TriangleFree.Graph
