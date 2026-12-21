-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Outer

@[expose] public section

/-!
Verification of the bit-string algorithms. The solver selected in the proof
only describes the already computed steps. The machine itself acts on lists
and never enumerates the feasible family. To recognize a factor it suffices
to count selected edges, since each degree is at most two.
-/
namespace BitMatch.Outer
open TriangleFree

variable {step : Update} {n m : ℕ}

private theorem implementation (ok : Steps step) (G : Graph n m) (w : Vec m) :
    ∃ oracle : Solver m, Valid G.family w oracle ∧ ∀ M ∈ G.family,
      step (input G w, List.ofFn M) = List.ofFn (advance M (oracle M)) := by
  classical
  have impl (M : Word m) : ∃ r : Reply m, M ∈ G.family →
      (∃ K, Exact G.family M K ∧ Correct M K w r) ∧
        step (input G w, List.ofFn M) = List.ofFn (advance M r) := by
    by_cases h : M ∈ G.family
    · obtain ⟨K, r, hx, hr, hstep⟩ := ok G w M ((G.mem_family M).mp h)
      exact ⟨r, fun _ => ⟨⟨K,hx,hr⟩, hstep⟩⟩
    · exact ⟨none, fun hM => (h hM).elim⟩
  let oracle := fun M => (impl M).choose
  exact ⟨oracle, fun M hM => ((impl M).choose_spec hM).1,
    fun M hM => ((impl M).choose_spec hM).2⟩

theorem solve_spec (ok : Steps step) (G : Graph n m) (w : Vec m) :
    ∃ M, solve step (input G w) = List.ofFn M ∧ Best G.family w M := by
  obtain ⟨oracle, valid, advance_eq⟩ := implementation ok G w
  have start : (Graph.emptyWord : Word m) ∈ G.family :=
    (G.mem_family _).mpr G.empty_feasible
  have rep (t : ℕ) :
      (fun old => step (input G w, old))^[t] (List.replicate m false) =
        List.ofFn (run oracle Graph.emptyWord t) := by
    induction t with
    | zero =>
      rw [run_zero]
      exact (List.ofFn_const m false).symm
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, run_succ]
      exact advance_eq _ (run_spec valid start t).1
  refine ⟨_, ?_, run_uniform valid start⟩
  have len : (input G w).2.1.length = m := List.length_ofFn
  simpa only [solve, len] using rep (rounds m)

theorem matching_spec (ok : Steps step) (G : Graph n m) (w : Vec m) :
    ∃ M, matching step (Raw.pack (input G w)) = List.ofFn M ∧ Best G.family w M := by
  rw [matching, Raw.parse_pack]
  exact solve_spec ok G w

private theorem count_edges (bits : List Bool) :
    (bits.map bit).sum = (bits.count true : ℚ) := by
  induction bits with
  | nil => simp
  | cons b bits ih => cases b <;> simp [bit, ih, add_comm]

private theorem degree_total (G : Graph n m) (M : Word m) :
    (∑ v, G.degree M v) = 2 * ((List.ofFn M).count true : ℚ) := by
  have endpoints (i : Fin m) : (∑ v, G.incidence v i) = 2 := by
    simpa [Graph.factorWeights] using G.factorWeights_apply (fun _ => 0) i
  rw [← count_edges, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
  unfold Graph.degree value
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, endpoints]; rfl

theorem factor_iff_count (G : Graph n m) (M : Word m) (hm : G.Feasible M) :
    G.Factor M ↔ (List.ofFn M).count true = n := by
  have eq := Finset.sum_eq_sum_iff_of_le
    (s := Finset.univ) (f := G.degree M) (g := fun _ => (2 : ℚ)) (fun v _ => hm.1 v)
  rw [degree_total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm (n : ℚ)] at eq
  simpa [Graph.Factor, hm] using eq.symm

theorem factor_spec (ok : Steps step) (G : Graph n m) (w : Vec m) :
    (∃ M, factor step (Raw.pack (input G w)) = true :: List.ofFn M ∧
      G.Factor M ∧ ∀ N, G.Factor N → value w N ≤ value w M) ∨
    (factor step (Raw.pack (input G w)) = [false] ∧ ¬ ∃ N, G.Factor N) := by
  obtain ⟨M, hsolve, best⟩ := solve_spec ok G (G.factorWeights w)
  have he : adjusted (input G w) = input G (G.factorWeights w) := by
    simp only [adjusted, input, bonusWeights_eq G w]
  have hcount := factor_iff_count G M ((G.mem_family _).mp best.1)
  have answer : factor step (Raw.pack (input G w)) = finish n (List.ofFn M) := by
    simp only [factor, Raw.parse_pack, he, hsolve]
    rfl
  rcases G.best_factor_or_infeasible best with ⟨hf, hi⟩ | hnone
  · refine Or.inl ⟨M, ?_, hf, hi⟩
    rw [answer, finish, ite_eq_left (decide_eq_true (hcount.mp hf))]
  · have hc : (List.ofFn M).count true ≠ n := fun h => hnone ⟨M, hcount.mpr h⟩
    refine Or.inr ⟨?_, hnone⟩
    rw [answer, finish, ite_eq_right (mt of_decide_eq_true hc)]

end BitMatch.Outer
