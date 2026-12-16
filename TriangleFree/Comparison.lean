-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Continuation
public import TriangleFree.DualSigned
public import TriangleFree.PairMassGate
public import TriangleFree.Optimization

@[expose] public section

/-! Composition of the comparison argument. A different laminar family may
be used at each observed gate. Only the objective credit is fixed in advance.
Large affine gates require neither joint readings nor outcome witnesses. -/
namespace TriangleFree.Dual
variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
    {F : Table n m ℚ} {C Ω : Type*} [Fintype C] [Nonempty C] [Fintype Ω] [DecidableEq Ω]

def withSingles (L : Finset (Finset (Fin m))) :=
  L ∪ Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m)))

theorem Compatible.withSingles {L : Finset (Finset (Fin m))} (h : Compatible L) :
    Compatible (Dual.withSingles L) := by
  intro T ht U hu
  rcases Finset.mem_union.mp ht with t | t
  · rcases Finset.mem_union.mp hu with u | u
    · exact h T t U u
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp u
    by_cases hi : i ∈ T
    · exact .inr (.inl (Finset.singleton_subset_iff.mpr hi))
    · exact .inr (.inr (Finset.disjoint_singleton_right.mpr hi))
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp t
  by_cases hi : i ∈ U
  · exact .inl (Finset.singleton_subset_iff.mpr hi)
  · exact .inr (.inr (Finset.disjoint_singleton_left.mpr hi))

namespace Observations

variable (P : Observations W C Ω) {c : Fin n → ℚ} {v : Fin n}

/-- An answer of positive probability may use its own local changes,
with repetitions. These are conic weights and need not sum to one. -/
def Witness (S : Domain n m) (A : Assignment n m) (F : Table n m ℚ)
    (c : Fin n → ℚ) (v : Fin n) : Prop :=
  ∃ (a : C) (credit : Ω → ℚ), (∀ i, (v,i) ∈ P.visible a) ∧
    c v ≤ ∑ x, P.mass a x * credit x ∧
    ∀ x, 0 < P.mass a x → ∀ L, Compatible L → ∃ μ : Word m → ℚ,
      (∀ X ∈ S v, 0 ≤ μ X) ∧
      (∀ T ∈ L, ∑ X ∈ S v, μ X * marked T (A v) X = |P.total a v T x|) ∧
      credit x ≤ ∑ X ∈ S v, μ X * (F v X - F v (A v))

theorem supplied (h : P.Witness S A F c v) : PairMass.Supplied S A F P.length c v := by
  obtain ⟨a,credit,seen,le,data⟩ := h
  intro L lam
  have chooseMass (x : Ω) : ∃ μ : Word m → ℚ, 0 < P.mass a x →
      (∀ X ∈ S v, 0 ≤ μ X) ∧
      (∀ T ∈ withSingles L, ∑ X ∈ S v, μ X * marked T (A v) X = |P.total a v T x|) ∧
      credit x ≤ ∑ X ∈ S v, μ X * (F v X - F v (A v)) := by
    by_cases pos : 0 < P.mass a x
    · obtain ⟨μ, hμ⟩ := data x pos _ lam.withSingles
      exact ⟨μ,fun _ => hμ⟩
    exact ⟨0,fun hp => (pos hp).elim⟩
  choose μ props using chooseMass
  obtain ⟨ν,nonneg,counts,gain⟩ :=
    P.average_masses seen (A v) (S v) (F v) (withSingles L) μ credit
      (fun x hp => (props x hp).1) (fun x hp => (props x hp).2.1)
      (fun x hp => (props x hp).2.2)
  exact ⟨ν, nonneg, fun T ht => counts T (Finset.mem_union_left _ ht),
    fun i => counts {i} (Finset.mem_union_right L (Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,rfl⟩)), le.trans gain⟩

theorem bound (h : ∀ v, Exchange (S v) (F v))
    (resolve : Search.ResolveCollision W S F) (ha : Feasible W S A)
    (opt : ∀ B, Feasible W S B → eval B F ≤ eval A F)
    (localData : ∀ v, P.Witness S A F c v ∨ PairMass.AffineGate W S A F P.length c v) :
    ∑ v, c v ≤ 0 := by
  apply lemma_seven (Search.dual_of_collision h ha resolve) ha opt P.rates
  apply PairMass.supply_with_affine_gates ha.1 P.rates
  intro v
  exact (localData v).imp (P.supplied) (fun gate => ⟨gate,P.vector_sum v⟩)

end Observations
end TriangleFree.Dual

namespace TriangleFree
open TriangleFree.Dual

/-- The gate system, the optimal assignment and the scores are fixed
before the direction is chosen. Only observations and credits may vary
with the lifted point. -/
structure Comparison {n m d r : ℕ} (G : Graph n m) (M : Word m) (L : Lift m d r)
    (w : Vec m) where
  gates : ℕ
  arity : ℕ
  W : Wires gates arity
  S : Domain gates arity
  F : Table gates arity ℚ
  A : Assignment gates arity
  exchange : ∀ v, Exchange (S v) (F v)
  finish : Search.FinishAfterFirst W S F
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

variable {n m d r : ℕ} {G : Graph n m} {M : Word m} {L : Lift m d r} {w : Vec m}

theorem Comparison.nonpos (D : Comparison G M L w) {y : Vec m} (hy : G.cone M L y) :
    dot w y ≤ 0 := by
  let := D.finiteC
  let := D.inhabitedC
  let := D.finiteΩ
  let := D.decEq
  obtain ⟨P,c,localData,pays⟩ := D.compare y hy
  exact pays.trans (P.bound D.exchange
    (Search.resolve_of_continuation D.exchange D.feasible D.finish) D.feasible D.optimal localData)

theorem conditions_of_comparisons (extend : L.Extends G.family M)
    (certify : ∀ w, Best G.family w M → G.Covered M w → (∀ i, 0 ≤ w i) →
      Nonempty (Comparison G M L w)) : G.Conditions M L := by
  refine ⟨extend,fun w hw hc hp y hy => ?_⟩
  obtain ⟨D⟩ := certify w hw hc hp
  exact D.nonpos hy

theorem exact_of_comparisons (hM : M ∈ G.family) (extend : L.Extends G.family M)
    (certify : ∀ w, Best G.family w M → G.Covered M w → (∀ i, 0 ≤ w i) →
      Nonempty (Comparison G M L w)) :
    Exact G.family M (G.cone M L) :=
  exact_at hM (conditions_of_comparisons extend certify)

end TriangleFree
