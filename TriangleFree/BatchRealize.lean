-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchShuffle
public import TriangleFree.BatchExact

@[expose] public section

/-!
What remains after commuting all the local projections. A realization
requires actual intermediate positions. In particular a neutral
correction alone is weaker than the turns required by Step.allowed.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P Z V : Position W D K} {F : Table n m ℚ} {A : Assignment n m}

namespace Position

def Realizes (P Z V : Position W D K) (L M : Fin n → List (ParitySite m)) :=
  ∃ Y, P.ProjectionHistory Y L ∧
    Y.GateStack (fun v => (forestAt (fun w => L w ++ M w) v).keys) Z ∧
    ∀ h ∈ Z.H, h ∈ Y.H ↔ 0 < V.payment.fee h

theorem NoStaticCut.unrealized (fail : P.NoStaticCut V) :
    ∃ (Z : Position W D K) (d : Port n m → ℝ) (l : ℝ) (seg : Z.LiveSegment d l),
      V = Z.refresh (seg.keep l seg.positive.le le_rfl) ∧ V.ZeroAgreement ∧
      Z.Positive ∧ Z.FundedRows ∧ (∃ J, P.Replay Z J) ∧
      ∀ J, P.Replay Z J → P.Inverted (fun v => (forestAt J v).keys) Z V ∧
        ∃ L M, P.Partitioned V Z J L M ∧
          (∀ v, GateTrack.Retains (J v) (L v) ∧ (M v).Pairwise ParitySite.Apart ∧
            Z.B.f v = ParitySites.project (L v ++ M v) ∘ id) ∧
          forestAt J = forestAt (fun v => L v ++ M v) ∧ ¬P.Realizes Z V L M := by
  obtain ⟨Z,d,l,seg,rfl,agree,pos,funds,existsReplay,defect⟩ := fail
  refine ⟨Z,d,l,seg,rfl,agree,pos,funds,existsReplay,fun J hist => ?_⟩
  obtain ⟨no,inv⟩ := defect J hist
  obtain ⟨L,M,split,all,same⟩ := hist.static.sort funds (seg.keep l seg.positive.le le_rfl)
  refine ⟨inv,L,M,split,all,same,?_⟩
  rintro ⟨Y,pre,tail,positive⟩
  rw [← same] at tail
  apply no
  refine ⟨Y,L,pre,tail,fun v => (all v).1,fun h hh => (positive h (tail.subset hh)).mp hh,
    fun h hh out => ?_⟩
  exact le_antisymm (not_lt.mp (mt (positive h hh).mpr out))
    ((Z.refresh (seg.keep l seg.positive.le le_rfl)).payment.nonneg h hh)

end Position

theorem exact_of_realizations (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D A)
    (realize : ∀ ε : ℝ, 0 < ε → ∃ d, IndependentOn Finset.univ d ∧
      Close D (liftTable ℝ F) (perturb F d) ε ∧
      ∃ P : Position W D (perturb F d), P.Blank ∧ P.Between ∧
        ∀ X V R a bad i k, P.Supported X R → X.Positive → X.Eligible a bad →
          X.Reserve a bad R → X.LiveRun a bad V i k → X.Stopped X a bad V →
          ∀ (Z : Position W D (perturb F d)) e t (seg : Z.LiveSegment e t),
            V = Z.refresh (seg.keep t seg.positive.le le_rfl) → V.ZeroAgreement →
            Z.Positive → Z.FundedRows → ∀ J, P.Replay Z J →
            P.Inverted (fun v => (Position.forestAt J v).keys) Z V →
            ∀ L M, P.Partitioned V Z J L M → P.Realizes Z V L M) :
    ∃ R A, Dual.Exact W D F R A := by
  apply exact_of_static_cuts exchange feas
  intro ε pos
  obtain ⟨d,ind,small,P,blank,mid,make⟩ := realize ε pos
  refine ⟨d,ind,small,P,blank,mid,?_⟩
  intro X V R a bad i k valid paid entry pool run stop block
  obtain ⟨Z,e,t,seg,eq,agree,positive,funds,⟨J,replay⟩,all⟩ := block.unrealized
  obtain ⟨inv,L,M,part,_,_,no⟩ := all J replay
  exact no (make X V R a bad i k valid paid entry pool run stop Z e t seg eq agree positive
    funds J replay inv L M part)

end TriangleFree.Search
