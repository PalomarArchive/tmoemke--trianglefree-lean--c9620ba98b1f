-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Theorem
meta import BitMatch.Theorem

/-!
This file checks both tasks on the same input graph
and prices. It imports the main theorem and can be compiled as a separate
test target after the main build.
-/
namespace BitMatch.Regression
open TriangleFree

/-- Every optimum of a strictly negative objective is the empty matching. -/
theorem matching_all_negative {f : List Bool → List Bool} (hf : Solves f)
    {n m : ℕ} (G : Graph n m) (w : Vec m) (h : ∀ i, w i < 0) :
    f (false :: instanceBits G w) = List.replicate m false := by
  obtain ⟨M,he,_,hb⟩ := (hf G w).1
  have hn : 0 ≤ value w M := by
    simpa [value,Graph.emptyWord,bit] using hb _ G.empty_feasible
  have hs : ∀ i ∈ Finset.univ, w i * bit (M i) ≤ 0 := by
    intro i _
    cases M i <;> simp [bit,(h i).le]
  have hz : (∑ i, w i * bit (M i)) = 0 := le_antisymm (Finset.sum_nonpos hs) hn
  have e : M = fun _ => false := by
    funext i
    have hh := (Finset.sum_eq_zero_iff_of_nonpos hs).mp hz i (Finset.mem_univ _)
    cases hi : M i with
    | false => rfl
    | true => simp [hi,bit,(h i).ne] at hh
  rw [he,e,List.ofFn_const]

/-- On the four-cycle the factor must contain all edges. Its leading bit indicates success. -/
theorem negative_cycle_both_tasks :
    machine 462 (false :: instanceBits cycle (fun _ => -1/3)) = [false,false,false,false] ∧
    machine 462 (true :: instanceBits cycle (fun _ => -1/3)) = [true,true,true,true,true] :=
  ⟨matching_all_negative (machine_spec 462 le_rfl) cycle (fun _ => -1/3) (by intro; norm_num),
   negative_cycle (machine_spec 462 le_rfl)⟩
#print axioms negative_cycle_both_tasks
end BitMatch.Regression

namespace BitMatch.Regression
-- Uncovered components of sizes 13 and 14 both pass the tip test.
private def boundaryChain (limit : ℕ) : Scan.Input :=
  (22,(List.range 41).map fun i =>
    if i < 21 then (i,i+1) else (i-21,i-19),
  (List.range 41).map fun i => decide (i < limit), [])
#guard Scan.tipsOK (boundaryChain 33)
#guard screen 462 (boundaryChain 32)
#guard !screen 462 (boundaryChain 33)
end BitMatch.Regression
