-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPlan

@[expose] public section

namespace TriangleFree.Graph
open Query Forest Stage Wiring Finset
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m}
    {T : Finset G.Page} {B : Stage n} {r : ℕ}
    {rep : (Model.mk (vacuous n) T w).Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout G w}

theorem Removed.nonpos (done : G.Removed M w T) (hm : G.Feasible M)
    (ne : T.Nonempty) (f : G.PricedForest M w T) (hk : 3391 ≤ k)
    {P : Law (Fin n) (Star m) k} (sound : Sound (G.starSpec (G.Screen M)) P) :
    dot w (gain (G.starSpec (G.Screen M)) M P.mass) ≤ 0 := by
  obtain ⟨_,_,_,ok,works⟩ := done.plan hm ne f
  obtain ⟨cert⟩ := ok.certificate hm sound hk (by omega) works
  exact cert.nonpos

/-- An obstruction requires a shared edge in *every* nonempty
ready priced family for this objective, even if the underlying graph
has many other triangles. No choice of path admits the reduced data. -/
theorem Violation.overlap (bad : G.Violation k M) (hk : 3391 ≤ k) :
    ∃ w, G.Critical k M w ∧
      ∀ T : Finset G.Page, T.Nonempty → (Model.mk (vacuous n) T w).Ready →
        G.PricedForest M w T →
        (∃ P ∈ T, ∃ Q ∈ T, P ≠ Q ∧ ∃ e ∈ P.val, e ∈ Q.val) ∧ ¬G.Removed M w T := by
  obtain ⟨w,P,h,sound,pos⟩ := bad
  refine ⟨w,h,?_⟩
  intro T ne ready f
  have hm := (G.mem_family M).mp h.best.1
  have no : ¬G.Removed M w T := fun done => pos.not_ge (done.nonpos hm ne f hk sound)
  exact ⟨Stage.overlap (A := atGraph G w T) (fun sep => no (f.separated hm ready sep)),no⟩

/-- One successful choice per critical objective suffices. Obligations
are restricted to overlapping families and inside those families to
the gates and coordinates removed by books. -/
theorem exact_of_removed (hm : G.Feasible M) (hk : 3391 ≤ k)
    (choose : ∀ w, G.Critical k M w →
      ∃ T : Finset G.Page, T.Nonempty ∧ (Model.mk (vacuous n) T w).Ready ∧
        G.PricedForest M w T ∧ (¬(atGraph G w T).Separated → G.Removed M w T)) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) := by
  have full : Exact G.family M (G.cone M (G.system k M)) := by
    apply (G.exact_iff_no_violation hm (by omega : 3 ≤ k)).mpr
    intro bad
    obtain ⟨w,crit,fail⟩ := bad.overlap hk
    obtain ⟨T,ne,ready,f,solve⟩ := choose w crit
    obtain ⟨⟨P,hP,Q,hQ,diff,e,ep,eq⟩,no⟩ := fail T ne ready f
    exact no (solve fun sep => disjoint_left.mp (sep P hP Q hQ diff) ep eq)
  have prof := G.profile_exact_of_system hm (by omega : 0 < k) full
  exact ⟨full,(G.profile_exact_iff hm (by omega : 3 ≤ k)).mp prof,prof⟩

/-- Unbounded size and degree, with arbitrary sharing of vertices.
The hypothesis here is disjointness of triangle *edges*. -/
theorem exact_of_disjoint_pages (hm : G.Feasible M) (hk : 3391 ≤ k)
    (dis : ∀ P Q : G.Page, P ≠ Q → Disjoint P.val Q.val) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) := by
  apply exact_of_removed hm hk
  intro w h
  obtain ⟨T,ne,ready,f⟩ := h.forest
  exact ⟨T,ne,ready,f,fun overlap => (overlap (fun P _ Q _ => dis P Q)).elim⟩

end TriangleFree.Graph
