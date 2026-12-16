-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireRouteVerify
public import TriangleFree.WireOptimum

@[expose] public section

namespace TriangleFree.Graph
open Forest Stage Wiring
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {w : Vec m} {M : Word m}
    {T : Finset G.Page} {B : Stage n} {r : ℕ}
    {rep : (Model.mk (vacuous n) T w).Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout G w}

theorem PricedForest.plan (f : G.PricedForest M w T) (hm : G.Feasible M)
    (ne : T.Nonempty) (h : Assembly (atGraph G w T) B r rep M () D Z L)
    {R : D.Routing G} (ok : R.Checked L M Z) :
    ∃ J : G.ChartPlan M w (D.complete G).gates (D.complete G).arity,
      J.Consistent ∧ ∀ i, J.Local i := by
  have pos := page_positive ne
  let _ : Nonempty (D.complete G).I := (D.doubled G).close_nonempty (by omega)
  obtain ⟨valid,_,best⟩ := f.closed hm h
  exact R.compile L ok valid best

/-- Sufficient on every assembly. No objective, reference, gate table,
slot labels, coefficient or chart supports have to be chosen here. -/
def WiredBooks (G : Graph n m) (M : Word m) : Prop :=
  ∀ (w : Vec m) (T : Finset G.Page) (B : Stage n) (r : ℕ)
    (rep : (Model.mk (vacuous n) T w).Replacement B.model),
    T.Nonempty → (Model.mk (vacuous n) T w).Ready → G.PricedForest M w T →
    BookPath (atGraph G w T) B r rep →
    ∀ (D : Panel n) (Z : D.State) (L : D.Layout G w),
      Assembly (atGraph G w T) B r rep M () D Z L → ∃ R : D.Routing G, R.Checked L M Z

theorem WiredBooks.pointwise (route : G.WiredBooks M) (hm : G.Feasible M) :
    G.PointwiseBooks M := by
  intro w T B r rep ne ready f path
  obtain ⟨D,Z,L,h⟩ := f.wire hm path
  obtain ⟨R,ok⟩ := route w T B r rep ne ready f path D Z L h
  exact ⟨_,_,f.plan hm ne h ok⟩

theorem WiredBooks.exact (route : G.WiredBooks M) (hm : G.Feasible M) (hk : 3391 ≤ k) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) :=
  (route.pointwise hm).exact hm hk

/-- Alternatively it suffices to find just one successful assembly per
critical objective. This allows choices made for the turn construction. -/
theorem exact_of_one_routing (hm : G.Feasible M) (hk : 3391 ≤ k)
    (choose : ∀ w, G.Critical k M w →
      ∃ (T : Finset G.Page) (B : Stage n) (r : ℕ)
        (rep : (Model.mk (vacuous n) T w).Replacement B.model)
        (D : Panel n) (Z : D.State) (L : D.Layout G w) (R : D.Routing G),
        T.Nonempty ∧ G.PricedForest M w T ∧ Assembly (atGraph G w T) B r rep M () D Z L ∧
        R.Checked L M Z) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) := by
  refine exact_from_books (d := 1130) (budget := by omega) hm (by omega) ?_
  intro w _ _ _ _ crit _ _ _ _ law sound
  obtain ⟨_,_,_,_,_,_,_,_,ne,f,h,ok⟩ := choose w crit
  obtain ⟨J,good,works⟩ := f.plan hm ne h ok
  exact good.certificate hm sound hk _ works

end TriangleFree.Graph
