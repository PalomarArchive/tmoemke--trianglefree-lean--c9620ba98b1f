-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBonusBlock
public import TriangleFree.CertBefore

@[expose] public section

/-!
The expression for the entire paid gate table can be pulled back
through a single contraction. This equality holds even on original
words which do not maximize in their fibers.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual TriangleFree.Dual.Reorder
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {T : X.L.Round k} {r : Port n m}

theorem Step.before_table (step : X.Step T Y r) (q : Port n m → ℝ)
    (v : Fin n) (U : Word m) (J : List (ParitySite m × ℝ)) :
    priced K X.H X.B.π X.B.fee v U + priceScore (X.before T Y q) v (X.B.f v U) +
      total (block (T.sites X.A v) (fun i => q (v,i)) ++ J) (X.B.f v U) =
    priced K Y.H Y.B.π Y.B.fee v U + priceScore q v (Y.B.f v U) + total J (Y.B.f v U) := by
  let B := T.sites X.A v
  let a := fun i => q (v,i)
  have out (i : Fin m) : (if T.away (v,i) then q (v,i) else 0) = outer B a i := by
    by_cases h : T.away (v,i)
    · rw [ite_eq_left h]
      symm
      apply outer_away
      intro s hs
      obtain ⟨j,l,w,_⟩ := T.mem_sites X.A hs
      exact ⟨fun e => (h j).1 (by rw [l,e]),fun e => (h j).2 (by rw [w,e])⟩
    obtain ⟨s,hs,hi⟩ := step.site_of_used h
    rw [ite_eq_right h,outer_used a hs hi]
  have split : priceScore (X.before T Y q) v (X.B.f v U) =
      priceScore (X.p - Y.p) v (X.B.f v U) + pay (outer B a) (X.B.f v U) := by
    simp only [before,priceScore,pay,Pi.add_apply,add_mul,Finset.sum_add_distrib,
      out,asScalar,indicator]
  have eq := total_block (T.sites_pairwise X.A v) a J (X.B.f v U)
  rw [step.raw,step.sites,split]
  change _ + (_ + pay (outer B a) _) + total (block B a ++ J) (X.B.f v U) =
    _ + pay a (ParitySites.project B (X.B.f v U)) + total J (ParitySites.project B (X.B.f v U))
  linarith only [eq]

end TriangleFree.Search.Cut
