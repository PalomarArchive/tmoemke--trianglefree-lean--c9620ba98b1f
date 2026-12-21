-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceLoop
public import StrongFace.FaceRealize

/-!
# Integer optimization and exact sign queries

The same discrete program applies to every nonempty binary family of
a fixed dimension. It uses no input-dependent real constants or real
operations other than signs of explicitly constructed integer forms.
-/

@[expose] public section
namespace StrongFace

def optCalls (m : ℕ) := (1 + 2*m*(m+1))*m
def signCalls (m : ℕ) := m*(m*((m+2)^2*(6*m+4)+4)+1)
def exponent (m : ℕ) := (m+2)^2 * (6*m+9) * (m+2)

def controller (m : ℕ) : Mixed m := (plan m).realize

variable {m : ℕ}

def exposeWith (O : Z m → Z m) (g : Z m → Bool) : Z m :=
  (controller m).run O g

noncomputable def expose (O : Z m → Z m) (w : R m) : Z m :=
  exposeWith O (signOracle w)

/-- Correctness holds for any choice of tied answers, with all real
maximizers retained. Both sorts of requests have polynomial magnitude
bit length. The counters include every batch entry. -/
theorem binary_reduction (S : Set (Z m)) (O : Z m → Z m) (w : R m)
    (hs : Binary S) (ho : Correct S O) :
    (controller m).Safe O (signOracle w) (2^exponent m) (optCalls m) (signCalls m) ∧
    Bdd (expose O w) (2^exponent m) ∧ face S (expose O w) = opt S w := by
  obtain ⟨clock,correct⟩ := plan_spec hs ho w
  have safe := Plan.safe_realize_tight clock
  rw [reserve_pow] at safe
  refine ⟨safe,safe.output,?_⟩
  rw [expose, exposeWith, controller, Plan.run_realize]
  exact correct

theorem expose_spec (S : Set (Z m)) (O : Z m → Z m) (w : R m)
    (hs : Binary S) (ho : Correct S O) : face S (expose O w) = opt S w :=
  (binary_reduction S O w hs ho).2.2

end StrongFace
