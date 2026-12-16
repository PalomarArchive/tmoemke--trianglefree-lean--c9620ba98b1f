-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.InspectBranches

@[expose] public section

/-! Cardinal bounds for the actual tables in the two searches. The
extension and adjacency counts measure candidate pairs before their
tests, excluding the cost of constructing and comparing finite sets. -/
namespace TriangleFree.Graph
open Finset Visible
variable {n m : ℕ} (G : Graph n m) {M N : Word m} {k : ℕ}
    {A B C : Finset (Fin n)} {L : List (Finset (Fin n))}

theorem checkChains_step {r : ℕ}
    (cap : ∀ l ∈ G.checkChains M N k, (G.chainHeads M N l).card ≤ r) :
    (G.checkChains M N (k+1)).card ≤ (G.checkChains M N k).card * r := by
  rw [checkChains_succ]
  exact card_biUnion_le_card_mul _ _ r (fun l hl => card_image_le.trans (cap l hl))

theorem checkChains_first (M N : Word m) :
    (G.checkChains M N 1).card ≤ n^3 := by
  have cap (l) (_ : l ∈ G.checkChains M N 0) :
      (G.chainHeads M N l).card ≤ n^3 :=
    (card_filter_le _ _).trans (G.checkTriangles_card M N)
  simpa only [checkChains_zero,card_singleton,one_mul] using G.checkChains_step cap

theorem chainHeads_start (h : B :: L ∈ G.checkChains M N (k+1)) :
    Tri (G.unionAdj M N) B := (G.mem_checkChains.mp h).2.1

theorem checkChains_card (branch : G.checkBranches M N = true) (k : ℕ) :
    (G.checkChains M N (k+2)).card ≤ n^3 * 3 * 2^k := by
  induction k with
  | zero =>
    rw [pow_zero,mul_one]
    refine le_trans (G.checkChains_step (r := 3) ?_) (Nat.mul_le_mul_right _ (G.checkChains_first M N))
    intro l hl
    have len := G.length_checkChains hl
    cases l with
    | nil => simp at len
    | cons B L => exact G.chainHeads_three branch (G.chainHeads_start hl)
  | succ k ih =>
    rw [pow_succ 2 k,← mul_assoc]
    refine le_trans (G.checkChains_step (r := 2) ?_) (Nat.mul_le_mul_right _ ih)
    intro l hl
    have len := G.length_checkChains hl
    rcases l with _|⟨B,_|⟨C,L⟩⟩
    · simp at len
    · simp at len
    have h := G.mem_checkChains.mp hl
    rw [fitsChain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact G.chainHeads_two branch h.2.1 h.2.2.1

theorem chain_candidates (branch : G.checkBranches M N = true) :
    (∑ k ∈ range 20, (G.checkChains M N k).card * (G.checkTriangles M N).card) ≤
      n^3 + (1 + 3 * (2^18 - 1)) * n^6 := by
  have bound (k : ℕ) : (∑ j ∈ range (k+2), (G.checkChains M N j).card *
      (G.checkTriangles M N).card) ≤ n^3 + (1 + 3 * (2^k - 1)) * n^6 := by
    induction k with
    | zero =>
      rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
      have one : (G.checkChains M N 0).card = 1 := by rw [checkChains_zero,card_singleton]
      rw [one,one_mul]
      refine le_trans (Nat.add_le_add (G.checkTriangles_card M N)
        (Nat.mul_le_mul (G.checkChains_first M N) (G.checkTriangles_card M N))) ?_
      exact le_of_eq (by ring)
    | succ k ih =>
      rw [sum_range_succ]
      refine le_trans (Nat.add_le_add ih
        (Nat.mul_le_mul (G.checkChains_card branch k) (G.checkTriangles_card M N))) ?_
      have eq : 2^(k+1)-1 = 2^k-1+2^k := by
        have : 0 < 2^k := by positivity
        rw [pow_succ]; omega
      rw [eq]
      exact le_of_eq (by ring)
  exact bound 18

theorem reach_candidates (M N : Word m) (A : Finset (Fin n)) :
    (∑ j ∈ range 18, (G.checkReach M N A j).card * (G.checkTriangles M N).card) ≤
      18 * n^6 := by
  refine le_trans (b := ∑ _j ∈ range 18, n^6) (sum_le_sum ?_) ?_
  · intro j _
    have ct := G.checkTriangles_card M N
    exact le_trans (Nat.mul_le_mul ((card_le_card (G.checkReach_sub M N A j)).trans ct) ct)
      (le_of_eq (by ring))
  simp

end TriangleFree.Graph
