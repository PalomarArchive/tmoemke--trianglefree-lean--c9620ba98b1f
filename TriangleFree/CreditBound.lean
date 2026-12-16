-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LaminarDual
public import TriangleFree.BatchComparison

@[expose] public section

/-!
Use the laminar dual in the comparison argument. Only the extension
and the actual comparison data are inputs to this graph reduction.
-/
namespace TriangleFree
open TriangleFree.Dual

variable {n m d r : ℕ} {G : Graph n m} {M : Word m} {L : Lift m d r} {w y : Vec m}

theorem CreditComparison.nonpos (D : CreditComparison G M L w) (hy : G.cone M L y) :
    dot w y ≤ 0 := by
  let := D.finiteC
  let := D.inhabitedC
  let := D.finiteΩ
  let := D.decEq
  obtain ⟨P,c,localData,pays⟩ := D.compare y hy
  exact pays.trans (P.bound D.exchange
    (Search.resolve_of_continuation D.exchange D.feasible
      (Search.finish_after_first D.exchange D.feasible)) D.feasible D.optimal localData)

theorem conditions_of_credits (extend : L.Extends G.family M)
    (certify : ∀ w, Best G.family w M → G.Covered M w → (∀ i, 0 ≤ w i) →
      Nonempty (CreditComparison G M L w)) : G.Conditions M L := by
  refine ⟨extend,fun w hw hc hp y hy => ?_⟩
  obtain ⟨D⟩ := certify w hw hc hp
  exact D.nonpos hy

theorem exact_of_credits (hM : M ∈ G.family) (extend : L.Extends G.family M)
    (certify : ∀ w, Best G.family w M → G.Covered M w → (∀ i, 0 ≤ w i) →
      Nonempty (CreditComparison G M L w)) :
    Exact G.family M (G.cone M L) :=
  exact_at hM (conditions_of_credits extend certify)

end TriangleFree
