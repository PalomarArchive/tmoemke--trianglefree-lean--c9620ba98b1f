-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ScenarioIndex
public import TriangleFree.ScenarioDegree
public import TriangleFree.ShiftCritical

@[expose] public section

/-! Each block specifies the entire degree profile of the first matching.
All answers use the canonical slack bits. For equal degree vectors the
second copy stays at the incumbent. Otherwise it repeats the first. -/
namespace TriangleFree.Graph
open Query Forest Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m} {p : Profile n}

structure Fixed (M : Word m) (p : Profile n) (s : Finset (Fin n × Star m)) : Prop where
  screen : G.Screen M s
  even : EvenStep p.shift
  degree : ∀ v a, (v,a) ∈ s → (a.1.val.card : ℚ) = G.degree M v - p.shift v
  second : ∀ v a, (v,a) ∈ s →
    a.2.1.val = if p.shift = 0 then G.starEdges M v else a.1.val
  slack : ∀ v a, (v,a) ∈ s →
    a.2.2.1 = decide (G.degree M v - p.shift v < 2) ∧
    a.2.2.2.1 = decide (G.degree M v - p.shift v = 0)

noncomputable def degreeBlock (M : Word m) (k : ℕ) (p : Profile n) :
    Lift m (starDim n m k) (starRows n m k) := G.starLift M k (G.Fixed M p)

theorem degreeBlock_mono {y : Vec m} (hk : 0 < k) (hy : (G.degreeBlock M k p).Projects y) :
    (G.system k M).Projects y := by
  obtain ⟨f,h,eq⟩ := (projects_iff (G.starSpec (G.Fixed M p)) M k hk y).mp hy
  refine (projects_iff (G.starSpec (G.Screen M)) M k hk y).mpr ⟨f,⟨h.nonneg,?_,h.step⟩,eq⟩
  intro s hs hp
  obtain ⟨coh,ok,more⟩ := h.sound s hs hp
  exact ⟨coh,ok,more.screen⟩

theorem fixed_law (hm : G.Feasible M) (hk : 1 < k) {P : Law (Fin n) (Star m) k}
    (h : Sound (G.starSpec (G.Fixed M p)) P) :
    G.cone M (G.degreeBlock M k p) (gain (G.starSpec (G.Fixed M p)) M P.mass) := by
  have simple : Sound (G.starSpec (G.Screen M)) P :=
    fun s hs pos => ⟨(h s hs pos).1,(h s hs pos).2.screen⟩
  refine ⟨(G.law_mem hm hk P simple).1,?_⟩
  apply (projects_iff (G.starSpec (G.Fixed M p)) _ k (by omega) _).mpr
  exact ⟨P.mass,⟨P.nonneg,fun s hs pos =>
    ⟨P.coherent_positive hs pos,h s hs pos⟩,P.step⟩,rfl⟩

theorem degreeBlock_sum {x : Profile n → Vec m} (hk : 0 < k)
    (all : ∀ q, (G.degreeBlock M k q).Projects (x q)) :
    (G.system k M).Projects (∑ q, x q) := by
  suffices ∀ U : Finset (Profile n), (G.system k M).Projects (∑ q ∈ U, x q) from this _
  intro U
  induction U using Finset.induction_on with
  | empty => rw [sum_empty]; exact (G.system k M).closed.zero
  | @insert q U h ih =>
    rw [sum_insert h]
    exact (G.system k M).closed.add _ _ (G.degreeBlock_mono hk (all q)) ih

end TriangleFree.Graph
