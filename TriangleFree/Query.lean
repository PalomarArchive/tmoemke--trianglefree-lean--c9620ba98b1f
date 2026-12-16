-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Lift

@[expose] public section

/-! Marginals on transcripts. Repeated questions need no special
convention because the transcript is a set of question-answer pairs. -/
namespace TriangleFree.Query

structure Law (V A : Type) [DecidableEq V] [DecidableEq A] [Fintype A] (k : ℕ) where
  mass : Finset (V × A) → ℚ
  nonneg : ∀ s, s.card ≤ k → 0 ≤ mass s
  unit : mass ∅ = 1
  step : ∀ s, s.card < k → ∀ v, ∑ a, mass (insert (v,a) s) = mass s
  conflict : ∀ s, s.card ≤ k → ∀ v a b, (v,a) ∈ s → (v,b) ∈ s → a ≠ b → mass s = 0

end TriangleFree.Query
