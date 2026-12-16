-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalTrack

@[expose] public section

/-!
Projected tables with arbitrary exterior adjustments. A push freezes
the fees of its children, while an exterior price change updates only
the still exposed fees. Adjustments on ordinary slots are unrestricted.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {m : ℕ}

namespace GateTrack

def Free (f : Word m → Word m) (s : ParitySite m) :=
  (∃ U, f U s.i = true) ∧ (∃ U, f U s.j = true)

def Clear (s : ParitySite m) (i : Fin m) := i ≠ s.i ∧ i ≠ s.j

def Live (t : GateTrack m) (a : Prices ℝ m) := ∀ i, t.atSlot i → 0 < a i

end GateTrack

inductive LocalShape (S : Finset (Word m)) :
    (Word m → ℝ) → (Word m → Word m) → GateTrack m → Prices ℝ m → Prop
  | start {F f a} {G : Word m → ℝ}
      (identity : f = id) (fiber : FiberMax S F f G) (exchange : Exchange (S.image f) G) :
      LocalShape S F f (GateTrack.empty m) a
  | move {F f t a} {G : Word m → ℝ} {b : Prices ℝ m}
      (prev : LocalShape S F f t a) (q : Prices ℝ m)
      (score : ∀ U, G U = F U + pay q (f U))
      (cost : ∀ i, t.atSlot i → b i = a i + q i) : LocalShape S G f t b
  | push {F f t a} {s : ParitySite m} {b : Prices ℝ m}
      (prev : LocalShape S F f t a) (free : GateTrack.Free f s)
      (paid : ∀ i, t.atSlot i → (i = s.i ∨ i = s.j) → 0 < a i)
      (zero : b s.i = 0)
      (keep : ∀ i, t.atSlot i → GateTrack.Clear s i → b i = a i) :
      LocalShape S F (s.project ∘ f) (t.push s (GateTrack.key f s)) b

end TriangleFree.Search.Position
