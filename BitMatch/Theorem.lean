-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Machine
public import BitMatch.DenseSpec
public import BitMatch.ScreenSpec
public import BitMatch.Length
public import BitMatch.Regressions

@[expose] public section

/-!
# Weighted triangle-free 2-matchings and 2-factors in deterministic polynomial bit time

The only machine input is a bit string. The tagged graph encodings give
the two specifications, for every finite simple graph and every signed
rational price vector. No witness, lift, feasible point or LP solver is
an input to the machine or a hypothesis of the theorem.
-/
namespace BitMatch
open TriangleFree

theorem step_spec (k : ℕ) (hk : 462 ≤ k) : Outer.Steps (step k) := by
  intro n m G w M hm
  have hd : (cells k (n,m)).length = Graph.indexedDim n m k := by
    simpa only [Dense.cols,Dense.input,List.length_ofFn] using Dense.cols_length G M k
  have hb := Dense.build_spec G M k (screen k) (by omega)
    (fun s hs => screen_spec k G M s hm hs)
  exact Caller.update_eq k _ G M w (G.build k M) hd hb (G.build_exact hk hm)

theorem machine_spec (k : ℕ) (hk : 462 ≤ k) : Solves (machine k) :=
  dispatch_spec (step_spec k hk)

/-- One finite, deterministic multitape Turing machine, with a common
polynomial time and space bound on every raw input. False selects
matching and true selects the factor task. -/
theorem unconditional :
    ∃ f : List Bool → List Bool, RationalLP.TidyPolyTime f ∧ Solves f :=
  ⟨machine 462, machine_time 462, machine_spec 462 le_rfl⟩

/-- The state type, number of tapes and both polynomial constants
are chosen before the graph dimensions and prices. The very same
machine satisfies both time bounds and both optimization specifications. -/
theorem turing_machine :
    ∃ (f : List Bool → List Bool) (k C D : ℕ) (Q : Type) (_ : Finite Q)
      (tm : Turing.MultiTapeTM k Bool Q), Solves f ∧
      (∀ bits : List Bool, tm.ComputesTidilyInTimeAndSpace bits (f bits)
        (C * (bits.length + 1)^D) (C * (bits.length + 1)^D)) ∧
      (∀ {n m : ℕ} (G : Graph n m) (w : Vec m) (mode : Bool),
        let bits := mode :: instanceBits G w
        tm.ComputesTidilyInTimeAndSpace bits (f bits)
          (C * (n + m + weightBits w + 1)^D) (C * (n + m + weightBits w + 1)^D)) := by
  obtain ⟨f,hf,hs⟩ := unconditional
  obtain ⟨k,C,D,Q,hQ,tm,raw,valid⟩ := Outer.tidy_input hf
  exact ⟨f,k,C,D,Q,hQ,tm,hs,raw,valid⟩

#print axioms turing_machine
#print axioms step_spec
#print axioms machine_spec
#print axioms unconditional
end BitMatch
