-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Recovery

@[expose] public section

/-! A solver-independent execution. No step inspects the family S. -/
namespace TriangleFree
variable {m : ℕ} {S : Finset (Word m)} {M : Word m} {K : Vec m → Prop} {w : Vec m}

/-- Infeasible section, or an exact value and the zero-feasibility oracle
for that optimal face. For nonpositive values the oracle is never called. -/
abbrev Reply (m : ℕ) := Option (ℚ × (Finset (Fin m) → Bool))

def Correct (M : Word m) (K : Vec m → Prop) (w : Vec m) : Reply m → Prop
  | none => ¬ ∃ y, K y ∧ dot (sign M) y = 1
  | some (v, ask) => Upper M K w v ∧ (∃ y, OnFace M K w v y) ∧
      (0 < v → ∀ Z, ask Z = true ↔ ZeroFeasible M K w v Z)

def advance (M : Word m) : Reply m → Word m
  | none => M
  | some (v, ask) => if 0 < v then recover M ask else M

theorem advance_spec (hM : M ∈ S) (hx : Exact S M K)
    {r : Reply m} (hr : Correct M K w r) :
    (advance M r = M ∧ Best S w M) ∨ Step S w M (advance M r) := by
  rcases r with _ | ⟨v, ask⟩
  · exact Or.inl ⟨rfl, best_of_empty hM hx hr w⟩
  · simp only [Correct] at hr
    rw [advance]
    split
    next hv => exact Or.inr (recover_step hx hr.1 hr.2.1 hv (hr.2.2 hv))
    next hv => exact Or.inl ⟨rfl, best_of_upper hM hx hr.1 (le_of_not_gt hv)⟩

abbrev Solver (m : ℕ) := Word m → Reply m

/-- Materialize each word before continuing. Otherwise evaluating an
edge can trigger fresh evaluations of earlier optimization queries. -/
def nextState (M : Word m) : Reply m → Vector Bool m
  | none => Vector.ofFn M
  | some (v, ask) =>
      if 0 < v then
        let Z := scan ask (List.finRange m) ∅
        Vector.ofFn (flipOutside M Z)
      else Vector.ofFn M

def update (solve : Solver m) (x : Vector Bool m) : Vector Bool m :=
  nextState x.get (solve x.get)

def states (solve : Solver m) (start : Word m) (k : ℕ) : Vector Bool m :=
  Nat.repeat (update solve) k (Vector.ofFn start)

/-- Stop as soon as the state is fixed. The remaining budget then costs
no solver calls. The implementation is tail recursive. -/
def untilFixed (solve : Solver m) : ℕ → Vector Bool m → Vector Bool m
  | 0, x => x
  | k + 1, x =>
      let y := update solve x
      if y = x then x else untilFixed solve k y

theorem untilFixed_eq (solve : Solver m) (k : ℕ) (x : Vector Bool m) :
    untilFixed solve k x = Nat.repeat (update solve) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [untilFixed]
    dsimp only
    split
    next fixed =>
      have stable (t : ℕ) : Nat.repeat (update solve) t x = x := by
        induction t with
        | zero => rfl
        | succ t ht => rw [Nat.repeat, ht, fixed]
      exact (stable _).symm
    next =>
      rw [ih]
      clear ih
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (update solve) ih

def run (solve : Solver m) (start : Word m) (k : ℕ) : Word m :=
  (states solve start k).get

theorem read_word (f : Word m) : (Vector.ofFn f).get = f := by
  funext i
  exact Vector.getElem_ofFn i.isLt

theorem read_next (M : Word m) (r : Reply m) : (nextState M r).get = advance M r := by
  rcases r with _ | ⟨v,ask⟩
  · exact read_word _
  · by_cases h : 0 < v <;> simp [nextState, advance, h, read_word, recover]

@[simp] theorem run_zero (solve : Solver m) (start : Word m) :
    run solve start 0 = start := read_word _

theorem run_succ (solve : Solver m) (start : Word m) (k : ℕ) :
    run solve start (k+1) = advance (run solve start k) (solve (run solve start k)) :=
  read_next _ _

def optimize (solve : Solver m) (start : Word m) (k : ℕ) : Word m :=
  (untilFixed solve k (Vector.ofFn start)).get

theorem optimize_eq (solve : Solver m) (start : Word m) (k : ℕ) :
    optimize solve start k = run solve start k := by
  rw [optimize, untilFixed_eq]
  rfl

/-- This assumption separates the LP theorem from the choice of a solver. -/
def Valid (S : Finset (Word m)) (w : Vec m) (solve : Solver m) : Prop :=
  ∀ M ∈ S, ∃ K, Exact S M K ∧ Correct M K w (solve M)

theorem run_spec {solve : Solver m} (ok : Valid S w solve) (start : M ∈ S)
    (T : ℕ) : run solve M T ∈ S ∧
    (Best S w (run solve M T) ∨ ∀ i < T, Step S w (run solve M i) (run solve M (i+1))) := by
  induction T with
  | zero => exact ⟨by simpa using start, Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨P, hx, hr⟩ := ok _ ih.1
    have hs : (run solve M (k+1) = run solve M k ∧ Best S w (run solve M k)) ∨
        Step S w (run solve M k) (run solve M (k+1)) := by
      rw [run_succ]
      exact advance_spec ih.1 hx hr
    rcases hs with ⟨he, hb⟩ | step
    · rw [he]
      exact ⟨ih.1, Or.inl hb⟩
    · refine ⟨step.1, Or.inr ?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · rcases ih.2 with best | prev
        · exact (step.2.1.not_ge (best.2 _ step.1)).elim
        · exact prev _ lt
      · exact step

end TriangleFree
