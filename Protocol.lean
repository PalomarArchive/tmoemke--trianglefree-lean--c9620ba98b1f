-- SPDX-License-Identifier: Apache-2.0
module


public import Solution

@[expose] public section

/-!
Expose the concrete graph algorithm and its bit streams in the notation
of the public challenge. This module records the original LP-query bounds. The
separate Turing-machine theorem in Solution.lean accounts for a concrete
implementation of the optimization tasks using feasibility queries.
-/

namespace TriangleFreePublication
variable {n m : ℕ}

-- These conversion lemmas are private in Solution.lean.
private theorem encodeDigits_eq (k n : ℕ) :
    encodeDigits k n = TriangleFree.encodeDigits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [encodeDigits, TriangleFree.encodeDigits, ih]

private theorem encodeRat_eq (q : ℚ) : encodeRat q = TriangleFree.encodeRat q := by
  simp only [encodeRat, TriangleFree.encodeRat, encodeNat, TriangleFree.encodeNat,
    encodeDigits_eq]

private theorem encodeLP_eq {p r : ℕ} (A : TriangleFree.Lp p r) :
    encodeLP A.row A.rhs A.obj = A.encode := by
  have er : encodeRat = TriangleFree.encodeRat := funext encodeRat_eq
  simp only [encodeLP, TriangleFree.Lp.encode, dimension, TriangleFree.Lp.dimension, er]
  rfl

private theorem maxCode_eq (v : Option ℚ) : maxCode v = TriangleFree.maxCode v := by
  cases v <;> simp only [maxCode, TriangleFree.maxCode, encodeRat_eq]

private theorem lpAnswer_eq {p r : ℕ} (A : TriangleFree.Lp p r) (v : Option ℚ) :
    lpAnswer A.row A.rhs A.obj v = A.Answers v := by
  cases v <;> rfl

private theorem lpFeasible_eq {p r : ℕ} (A : TriangleFree.Lp p r) :
    lpFeasible A.row A.rhs = A.Feasible := rfl

private theorem weightBits_eq (w : Vec m) : weightBits w = TriangleFree.weightBits w := rfl

/-- The independently specified service contract agrees with the one
used in the graph reduction. -/
theorem exactService_iff (s : Service) :
    exactService s ↔ TriangleFree.Service.ExactLP s := by
  constructor
  · intro h
    constructor
    · intro p r A ha
      have ha' : ∃ v, lpAnswer A.row A.rhs A.obj v := by
        simpa only [lpAnswer_eq] using ha
      simpa only [lpAnswer_eq, encodeLP_eq, maxCode_eq] using
        h.1 p r A.row A.rhs A.obj ha'
    · intro p r A
      simpa only [lpFeasible_eq, encodeLP_eq] using h.2 p r A.row A.rhs A.obj
  · intro h
    constructor
    · intro p r row rhs obj ha
      let A : TriangleFree.Lp p r := ⟨row,rhs,obj⟩
      change ∃ v, lpAnswer A.row A.rhs A.obj v ∧
        s (false :: encodeLP A.row A.rhs A.obj) = maxCode v
      change ∃ v, lpAnswer A.row A.rhs A.obj v at ha
      simp only [lpAnswer_eq, encodeLP_eq, maxCode_eq] at ha ⊢
      exact h.maximum A ha
    · intro p r row rhs obj
      let A : TriangleFree.Lp p r := ⟨row,rhs,obj⟩
      change ∃ b : Bool, (b = true ↔ lpFeasible A.row A.rhs) ∧
        s (true :: encodeLP A.row A.rhs A.obj) = [b]
      simpa only [lpFeasible_eq, encodeLP_eq] using h.decision A

/-- Satisfiability, without a running time assertion. -/
theorem exists_exactService : ∃ s, exactService s := by
  obtain ⟨s,h⟩ := TriangleFree.Service.exists_exact
  exact ⟨s,(exactService_iff s).mpr h⟩

/-- The actual matching and its encoded requests in order. -/
def matchingRun (G : TriangleFree.Graph n m) (s : Service) (w : Vec m) :
    Word m × List (List Bool) :=
  let run := G.matching (TriangleFree.Service.oracle s) w 462
  (run.1, run.2.map (G.callBits (G.build 462) w))

/-- The factor, if one exists, and the requests for the shifted objective. -/
def factorRun (G : TriangleFree.Graph n m) (s : Service) (w : Vec m) :
    Option (Word m) × List (List Bool) :=
  let run := G.factor (TriangleFree.Service.oracle s) w 462
  (run.1, run.2.map (G.callBits (G.build 462) (G.factorWeights w)))

/-- Correctness and communication bounds for these particular runs. -/
theorem concrete_optimization (G : TriangleFree.Graph n m) (s : Service)
    (w : Vec m) (h : exactService s) :
    let X := matchingRun G s w
    let F := factorRun G s w
    (feasible G.edge X.1 ∧ (∀ Y, feasible G.edge Y → value w Y ≤ value w X.1) ∧
      traceBounds n s w X.2) ∧
    ((F.1 = none ↔ ¬ ∃ Y, factorFeasible G.edge Y) ∧
      (∀ Y, F.1 = some Y →
        factorFeasible G.edge Y ∧ ∀ Z, factorFeasible G.edge Z → value w Z ≤ value w Y) ∧
      traceBounds n s w F.2) := by
  have service := (exactService_iff s).mp h
  have opt := G.optimize_graph s w service
  obtain ⟨⟨_, ht⟩, ⟨_, hf⟩⟩ := G.binary_reduction s w (k := 462) le_rfl service
  refine ⟨⟨opt.1.1, opt.1.2, ?_⟩, ⟨opt.2.1, opt.2.2, ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [matchingRun, List.length_map] using ht.calls
    · simpa only [matchingRun, List.flatMap_map, id, weightBits_eq] using ht.requests
    · simpa only [matchingRun, List.flatMap_map, weightBits_eq] using ht.responses
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [factorRun, List.length_map] using hf.calls
    · simpa only [factorRun, List.flatMap_map, id, weightBits_eq] using hf.requests
    · simpa only [factorRun, List.flatMap_map, weightBits_eq] using hf.responses

end TriangleFreePublication

/-!
An execution is a sequence of questions on bit strings. The program can
inspect a reply only after asking the corresponding question. The interpreter
records each question itself. We compare these executions with the existing
drivers even when the replies are inconsistent or malformed.
-/
namespace TriangleFreePublication

abbrev Bits := List Bool

inductive Protocol (α : Type) where
  | done (a : α)
  | ask (q : Bits) (next : Bits → Protocol α)

namespace Protocol
variable {α : Type} {n m : ℕ}

/-- The accumulating list is in reverse chronological order. -/
def run (s : Service) : Protocol α → List Bits → α × List Bits
  | .done a, log => (a, log)
  | .ask q next, log => run s (next (s q)) (q :: log)

def execute (p : Protocol α) (s : Service) : α × List Bits :=
  let r := run s p []
  (r.1, r.2.reverse)

private theorem run_agree (p : Protocol α) (s t : Service) (log : List Bits)
    (h : ∀ q ∈ (run s p log).2, s q = t q) :
    (∀ q ∈ log, s q = t q) ∧ run s p log = run t p log := by
  induction p generalizing log with
  | done => exact ⟨h,rfl⟩
  | ask q next ih =>
    rw [run] at h
    obtain ⟨old,eq⟩ := ih (s q) (q :: log) h
    refine ⟨fun u hu => old u (List.mem_cons_of_mem _ hu), ?_⟩
    rw [run,run,← old q List.mem_cons_self]
    exact eq

/-- Agreement on one execution's questions determines both result and log. -/
theorem replay (p : Protocol α) (s t : Service)
    (h : ∀ q ∈ (p.execute s).2, s q = t q) : p.execute s = p.execute t := by
  simp only [execute,List.mem_reverse] at h
  simp only [execute,(run_agree p s t [] h).2]

variable (G : TriangleFree.Graph n m) (w : Vec m)

def code := G.callBits (G.build 462) w

/-- Try to keep the current coordinate fixed. Record negative answers too. -/
def sweep (M : Word m) (v : ℚ) (finish : Finset (Fin m) → Protocol α) :
    List (Fin m) → Finset (Fin m) → Protocol α
  | [], Z => finish Z
  | i :: is, Z =>
    let trial := insert i Z
    .ask (code G w (.faceLP M v trial)) fun b =>
      sweep M v finish is (if b == [true] then trial else Z)

def parse (b : Bits) : Option ℚ :=
  match TriangleFree.readMaxCode b with
  | some (v,[]) => v
  | _ => none

def step (x : Vector Bool m) (finish : Vector Bool m → Protocol α) : Protocol α :=
  let M := x.get
  .ask (code G w (.sectionLP M)) fun b =>
    match parse b with
    | none => finish (Vector.ofFn M)
    | some v =>
      if 0 < v then
        sweep G w M v (fun Z => finish (Vector.ofFn (TriangleFree.flipOutside M Z)))
          (List.finRange m) ∅
      else finish (Vector.ofFn M)

def loop (finish : Vector Bool m → Protocol α) : ℕ → Vector Bool m → Protocol α
  | 0, x => finish x
  | k+1, x => step G w x fun y =>
      if y = x then finish x else loop finish k y

private theorem sweep_run (s : Service) (M : Word m) (v : ℚ)
    (finish : Finset (Fin m) → Protocol α)
    (xs : List (Fin m)) (Z : Finset (Fin m)) (log : List (TriangleFree.Counted.Call m)) :
    run s (sweep G w M v finish xs Z) (log.map (code G w)) =
      let r := TriangleFree.Counted.scan M v
        (fun Y => s (code G w (.faceLP M v Y)) == [true]) xs Z log
      run s (finish r.1) (r.2.map (code G w)) := by
  induction xs generalizing Z log with
  | nil => rfl
  | cons i is ih =>
    rw [sweep,run]
    exact ih _ (.faceLP M v (insert i Z) :: log)

private theorem step_run (s : Service) (x : Vector Bool m)
    (finish : Vector Bool m → Protocol α) (log : List (TriangleFree.Counted.Call m)) :
    run s (step G w x finish) (log.map (code G w)) =
      let r := TriangleFree.Counted.update (G.driver (TriangleFree.Service.oracle s) w 462) x log
      run s (finish r.1) (r.2.map (code G w)) := by
  let M := x.get
  let q := code G w (.sectionLP M)
  let log' := TriangleFree.Counted.Call.sectionLP M :: log
  simp only [step,run,TriangleFree.Counted.update,TriangleFree.Graph.driver,
    TriangleFree.Graph.oracleReply]
  change _ = let r := TriangleFree.Counted.next M log' ((parse (s q)).map
    (fun v => (v, fun Y => s (code G w (.faceLP M v Y)) == [true])))
    run s (finish r.1) (r.2.map (code G w))
  cases parse (s q) with
  | none => rfl
  | some v =>
    by_cases pos : 0 < v
    · simp only [Option.map_some,TriangleFree.Counted.next,ite_eq_left pos]
      exact sweep_run G w s M v _ _ _ log'
    · simp only [Option.map_some,TriangleFree.Counted.next,ite_eq_right pos]
      rfl

private theorem loop_run (s : Service) (finish : Vector Bool m → Protocol α) (k : ℕ)
    (x : Vector Bool m) (log : List (TriangleFree.Counted.Call m)) :
    run s (loop G w finish k x) (log.map (code G w)) =
      let r := TriangleFree.Counted.untilFixed (G.driver (TriangleFree.Service.oracle s) w 462)
        k x log
      run s (finish r.1) (r.2.map (code G w)) := by
  induction k generalizing x log with
  | zero => rfl
  | succ k ih =>
    rw [loop,step_run]
    simp only [TriangleFree.Counted.untilFixed]
    split
    · rfl
    · exact ih _ _

/-- Start with the empty matching and stop at the first fixed point. -/
def solve (finish : Word m → α) : Protocol α :=
  loop G w (fun x => .done (finish x.get)) (TriangleFree.rounds m)
    (Vector.ofFn TriangleFree.Graph.emptyWord)

private theorem solve_run (finish : Word m → α) (s : Service) :
    (solve G w finish).execute s =
      (finish (matchingRun G s w).1, (matchingRun G s w).2) := by
  have e := loop_run G w s (fun x => Protocol.done (finish x.get)) (TriangleFree.rounds m)
    (Vector.ofFn TriangleFree.Graph.emptyWord) []
  simp only [List.map_nil,run] at e
  simp only [solve,execute,e,matchingRun,TriangleFree.Graph.matching,
    TriangleFree.Counted.optimize,List.map_reverse]
  rfl

/-- Neither program has access to a service as an argument. -/
def matching : Protocol (Word m) := solve G w id

def factor : Protocol (Option (Word m)) :=
  solve G (G.factorWeights w) fun X => if ∀ v, G.degree X v = 2 then some X else none

/-- The interpreter records exactly the bit strings in the concrete logs,
including their order and multiplicities. This holds for arbitrary replies. -/
theorem faithful (s : Service) :
    (matching G w).execute s = matchingRun G s w ∧
    (factor G w).execute s = factorRun G s w := by
  constructor
  · exact solve_run G w id s
  · exact solve_run G (G.factorWeights w)
      (fun X => if ∀ v, G.degree X v = 2 then some X else none) s

private theorem run_suffix (p : Protocol α) (s : Service) (log : List Bits) :
    ∃ ys, (run s p log).2.reverse = log.reverse ++ ys := by
  induction p generalizing log with
  | done => exact ⟨[],(List.append_nil _).symm⟩
  | ask q next ih =>
    obtain ⟨ys,e⟩ := ih (s q) (q :: log)
    exact ⟨q :: ys,by simp only [run,e,List.reverse_cons,List.append_assoc,List.singleton_append]⟩

private theorem starts (s : Service) (q : Bits) (next : Bits → Protocol α) :
    ∃ rest, ((ask q next).execute s).2 = q :: rest := by
  obtain ⟨l,e⟩ := run_suffix (next (s q)) s [q]
  exact ⟨l,e⟩

/-- On a nonempty edge set the first query is the normalized LP at the
empty matching, even if the answer will cause immediate termination. -/
theorem first_request (finish : Word m → α) (s : Service) (hm : 0 < m) :
    ∃ rest, ((solve G w finish).execute s).2 =
      code G w (.sectionLP TriangleFree.Graph.emptyWord) :: rest := by
  have pos : 0 < TriangleFree.rounds m := by
    unfold TriangleFree.rounds TriangleFree.blocks
    exact Nat.mul_pos (Nat.mul_pos (lt_min (by omega) (by omega)) hm) hm
  unfold solve
  cases h : TriangleFree.rounds m with
  | zero => omega
  | succ k =>
    rw [loop]
    simp only [step,TriangleFree.read_word]
    exact starts s _ _

/-- Correctness and communication for the two specified adaptive programs. -/
theorem correct (s : Service) (h : exactService s) :
    let X := (matching G w).execute s
    let F := (factor G w).execute s
    (feasible G.edge X.1 ∧ (∀ Y, feasible G.edge Y → value w Y ≤ value w X.1) ∧
      traceBounds n s w X.2) ∧
    ((F.1 = none ↔ ¬ ∃ Y, factorFeasible G.edge Y) ∧
      (∀ Y, F.1 = some Y →
        factorFeasible G.edge Y ∧ ∀ Z, factorFeasible G.edge Z → value w Z ≤ value w Y) ∧
      traceBounds n s w F.2) := by
  rw [(faithful G w s).1,(faithful G w s).2]
  exact concrete_optimization G s w h

/-- The caller's own work is separate. This bound sums the supplied
per-request costs over the questions recorded by the interpreter. -/
theorem service_cost (s : Service) (h : exactService s) (cost : Bits → ℕ) {a d : ℕ}
    (time : ∀ msg, cost msg ≤ a * (msg.length + 1)^d) :
    let budget := TriangleFree.Graph.oracleBudget 462 n m (weightBits w) a d
    (((matching G w).execute s).2.map cost).sum ≤ budget ∧
    (((factor G w).execute s).2.map cost).sum ≤ budget := by
  rw [(faithful G w s).1,(faithful G w s).2]
  simp only [matchingRun,factorRun,List.map_map]
  exact G.oracle_time w (k := 462) le_rfl ((exactService_iff s).mp h) cost time

end Protocol
end TriangleFreePublication
