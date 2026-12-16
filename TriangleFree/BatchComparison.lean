-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchExact
public import TriangleFree.Comparison

@[expose] public section

/-!
Positive total credit at an optimal assignment rules out every exact
laminar dual. Thus every sufficiently close independent perturbation
has a gap and a search reaching an unresolved expiration. A violation
of the graph cone identity supplies such credits for every comparison
at one covered nonnegative objective.
-/
namespace TriangleFree.Dual.Observations
open TriangleFree.Search

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
    {F : Table n m ℚ} {C Ω : Type*} [Fintype C] [Nonempty C] [Fintype Ω] [DecidableEq Ω]
    (P : Observations W C Ω) {c : Fin n → ℚ}

theorem necessary_crossing (exchange : ∀ v, Exchange (S v) (F v)) (ha : Feasible W S A)
    (opt : ∀ B, Feasible W S B → eval B F ≤ eval A F)
    (localData : ∀ v, P.Witness S A F c v ∨ PairMass.AffineGate W S A F P.length c v)
    (positive : 0 < ∑ v, c v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d, IndependentOn Finset.univ d →
      Close S (liftTable ℝ F) (perturb F d) ε →
      GapAt W S (perturb F d) ∧ ∃ X : Position W S (perturb F d), X.Blank ∧ X.Between ∧
        X.PrefixStop ∧ X.UnresolvedOrder := by
  suffices fails : ¬ ∃ R B, Dual.Exact W S F R B by
    obtain ⟨ε,pos,all⟩ := Search.necessary_order exchange ha fails
    refine ⟨ε,pos,fun d ind close => ?_⟩
    obtain ⟨gap,⟨X,blank,mid⟩,block⟩ := all d ind close
    exact ⟨gap,X,blank,mid,block X blank mid⟩
  intro exactDual
  have approx : Approx W S F := by
    intro ε hp
    exact ⟨F,fun _ _ _ => by simpa only [sub_self,abs_zero] using hp.le,exactDual⟩
  apply positive.not_ge
  apply lemma_seven approx ha opt P.rates
  apply PairMass.supply_with_affine_gates ha.1 P.rates
  intro v
  exact (localData v).imp P.supplied (fun gate => ⟨gate,P.vector_sum v⟩)

end TriangleFree.Dual.Observations

namespace TriangleFree
open TriangleFree.Dual TriangleFree.Search

/-- All gate data are fixed at a supporting objective before a
direction is chosen. The observations and credits may depend on that
direction. No hypothesis about the outcome of the search is imposed. -/
structure CreditComparison {n m d r : ℕ} (G : Graph n m) (M : Word m) (L : Lift m d r)
    (w : Vec m) where
  gates : ℕ
  arity : ℕ
  W : Wires gates arity
  S : Domain gates arity
  F : Table gates arity ℚ
  A : Assignment gates arity
  exchange : ∀ v, Exchange (S v) (F v)
  feasible : Feasible W S A
  optimal : ∀ B, Feasible W S B → eval B F ≤ eval A F
  C : Type
  Ω : Type
  [finiteC : Fintype C]
  [inhabitedC : Nonempty C]
  [finiteΩ : Fintype Ω]
  [decEq : DecidableEq Ω]
  compare : ∀ y, G.cone M L y →
    ∃ (P : Observations W C Ω) (c : Fin gates → ℚ),
      (∀ v, P.Witness S A F c v ∨ PairMass.AffineGate W S A F P.length c v) ∧
        dot w y ≤ ∑ v, c v

variable {n m d r : ℕ} {G : Graph n m} {M : Word m} {L : Lift m d r} {w y : Vec m}

def Comparison.credits (D : Comparison G M L w) : CreditComparison G M L w where
  gates := D.gates
  arity := D.arity
  W := D.W
  S := D.S
  F := D.F
  A := D.A
  exchange := D.exchange
  feasible := D.feasible
  optimal := D.optimal
  C := D.C
  Ω := D.Ω
  finiteC := D.finiteC
  inhabitedC := D.inhabitedC
  finiteΩ := D.finiteΩ
  decEq := D.decEq
  compare := D.compare

namespace CreditComparison

variable (D : CreditComparison G M L w)

/-- The violating direction, its actual observations and compensating
credits, and the obstruction for the fixed gate system. -/
def Failure (y : Vec m) : Prop :=
  letI := D.finiteC
  letI := D.inhabitedC
  letI := D.finiteΩ
  letI := D.decEq
  ∃ (P : Observations D.W D.C D.Ω) (c : Fin D.gates → ℚ),
    (∀ v, P.Witness D.S D.A D.F c v ∨ PairMass.AffineGate D.W D.S D.A D.F P.length c v) ∧
    dot w y ≤ ∑ v, c v ∧ 0 < ∑ v, c v ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, IndependentOn Finset.univ δ →
      Close D.S (liftTable ℝ D.F) (perturb D.F δ) ε →
      GapAt D.W D.S (perturb D.F δ) ∧
        ∃ X : Position D.W D.S (perturb D.F δ), X.Blank ∧ X.Between ∧ X.PrefixStop ∧ X.UnresolvedOrder

theorem crossing (hy : G.cone M L y) (gain : 0 < dot w y) : D.Failure y := by
  let := D.finiteC
  let := D.inhabitedC
  let := D.finiteΩ
  let := D.decEq
  obtain ⟨P,c,localData,pays⟩ := D.compare y hy
  have pos := gain.trans_le pays
  exact ⟨P,c,localData,pays,pos,P.necessary_crossing D.exchange D.feasible D.optimal localData pos⟩

end CreditComparison

/-- One objective and one direction work for every proposed comparison
at that objective. -/
theorem graph_crossing_all (hM : M ∈ G.family) (extend : L.Extends G.family M)
    (fails : ¬ Exact G.family M (G.cone M L)) :
    ∃ w, Best G.family w M ∧ G.Covered M w ∧ (∀ i, 0 ≤ w i) ∧
      ∃ y, G.cone M L y ∧ 0 < dot w y ∧ ∀ D : CreditComparison G M L w, D.Failure y := by
  have neg : ¬ ∀ w, Best G.family w M → G.Covered M w → (∀ i, 0 ≤ w i) →
      ∀ y, G.cone M L y → dot w y ≤ 0 := fun h => fails (exact_at hM ⟨extend,h⟩)
  push Not at neg
  obtain ⟨w,hw,hc,hp,y,hy,gain⟩ := neg
  exact ⟨w,hw,hc,hp,y,hy,gain,fun D => D.crossing hy gain⟩

theorem necessary_graph_crossing (hM : M ∈ G.family) (extend : L.Extends G.family M)
    (certify : ∀ w, Best G.family w M → G.Covered M w → (∀ i, 0 ≤ w i) →
      Nonempty (CreditComparison G M L w))
    (fails : ¬ Exact G.family M (G.cone M L)) :
    ∃ w, Best G.family w M ∧ G.Covered M w ∧ (∀ i, 0 ≤ w i) ∧
      ∃ y, G.cone M L y ∧ 0 < dot w y ∧ ∃ D : CreditComparison G M L w, D.Failure y := by
  obtain ⟨w,hw,hc,hp,y,hy,gain,all⟩ := graph_crossing_all hM extend fails
  obtain ⟨D⟩ := certify w hw hc hp
  exact ⟨w,hw,hc,hp,y,hy,gain,D,all D⟩

end TriangleFree
