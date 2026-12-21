-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarCompare
public import TriangleFree.StarVisible
public import TriangleFree.StarSparse
public import TriangleFree.InnerRigid
public import TriangleFree.NetFull
public import TriangleFree.NetSum
public import TriangleFree.NetExplore
public import TriangleFree.DoubleWidth

@[expose] public section

/-! A concrete uniform hierarchy. The tests read only the queried
stars, the input graph and the incumbent. All directions of actual
matchings extend, irrespective of degree, width or triangle overlap. -/
namespace TriangleFree.Graph
open Query DoubleWord Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m}

structure Screen (M : Word m) (s : Finset (Fin n × Star m)) : Prop where
  signed : G.signOK (G.double M) s
  short : G.Short M (reported s)
  paired : G.Paired M s
  nets : G.netOK M s
  zero : G.zeroOK M s

/-- The four tests on a transcript. In particular every visible
component is counted, whether or not its vertices have all been queried. -/
structure FourTests (M : Word m) (s : Finset (Fin n × Star m)) : Prop where
  stars : G.starOK s
  signs : G.signOK (G.double M) s
  visible : (∀ x y, G.unionAdj M (reported s) x y → (G.tips M (reported s) x y).card ≤ 2) ∧
    ∀ A, Visible.Tri (G.unionAdj M (reported s)) A →
      (Visible.component (G.unionAdj M (reported s)) A).card ≤ 13
  components : G.Paired M s ∧ G.netOK M s ∧ G.zeroOK M s

theorem allow_iff_four {s : Finset (Fin n × Star m)} :
    (G.starSpec (G.Screen M)).allow s ↔ G.FourTests M s := by
  constructor
  · rintro ⟨ok,h⟩
    exact ⟨ok,h.signed,⟨h.short.tips,h.short.bound13⟩,h.paired,h.nets,h.zero⟩
  · rintro ⟨ok,signs,⟨tips,bound⟩,paired,net,zero⟩
    exact ⟨ok,signs,⟨tips,bound⟩,paired,net,zero⟩

noncomputable def system (k : ℕ) (M : Word m) : Lift m (starDim n m k) (starRows n m k) :=
  G.starLift M k (G.Screen M)

/-- The same choice of labels works simultaneously for every restriction. -/
theorem screen_reports {B : DoubleWord n m} (hm : G.Feasible M) (hb : G.DoubleFeasible B)
    (hi : Indecomposable G.doubleFamily (G.double M) B) :
    ∃ tags, ∀ s, Reports (G.encodeStar hb tags) s → G.Screen M s := by
  have rigid := G.rigid_of_double (G.double_feasible hm) hb hi
  rw [first_double] at rigid
  obtain ⟨tags,replay,legal⟩ := G.first_replay hm hb hi
  exact ⟨tags,fun s r => ⟨legal s r,G.short_encode hm hb rigid tags r,
    G.paired_encode hm hb rigid tags r,G.first_net hb tags replay r,
    G.zeroOK_encode hb tags replay r⟩⟩

theorem system_labels (hm : G.Feasible M) (k : ℕ) : G.Labels M k (G.Screen M) := by
  intro B hb _ hi
  obtain ⟨tags,h⟩ := G.screen_reports hm hb hi
  exact ⟨tags,fun s _ => h s⟩

theorem system_extends (hm : G.Feasible M) (hk : 0 < k) :
    (G.system k M).Extends G.family M :=
  G.star_extends hm hk (G.system_labels hm k)

theorem system_forward (hm : G.Feasible M) (hk : 0 < k) {y : Vec m}
    (hy : InCone G.family M y) : G.cone M (G.system k M) y :=
  G.cone_forward (G.system_extends hm hk) y hy

theorem system_ordinary (hm : G.Feasible M) (hk : 3 ≤ k)
    {w y : Vec m} (opt : Ordinary.Unrestricted G M w) (hy : G.cone M (G.system k M) y) :
    dot w y ≤ 0 :=
  Ordinary.cone_bound (test := G.Screen M) hm hk (fun _ h => h.signed) opt hy

theorem system_free (hm : G.Feasible M) (hk : 3 ≤ k)
    (free : ∀ i j l, ¬ G.Triangle i j l) : G.Conditions M (G.system k M) := by
  refine ⟨G.system_extends hm (by omega),fun w best _ _ y hy => ?_⟩
  exact G.system_ordinary hm hk (fun X deg => best.2 X ((G.mem_family _).mpr
    ⟨deg,fun i j l tri => (free i j l tri).elim⟩)) hy

theorem system_width (hm : G.Feasible M) (hk : 0 < k) (width : G.WidthBelow k) :
    G.Conditions M (G.system k M) := by
  refine ⟨G.system_extends hm hk,fun w best _ _ _ hy => ?_⟩
  exact Query.bound (D := G.starSpec (G.Screen M)) hk
    (fun P sound => G.width_bound width P sound w best) hy.2

theorem system_cover (hm : G.Feasible M) (C : Finset (Fin n))
    (cover : ∀ i, (G.edge i).1 ∈ C ∨ (G.edge i).2 ∈ C) (small : C.card < k) :
    G.Conditions M (G.system k M) := by
  have hk : 0 < k := by omega
  refine ⟨G.system_extends hm hk,fun w best _ _ _ hy => ?_⟩
  exact Query.bound (D := G.starSpec (G.Screen M)) hk
    (fun P sound => G.cover_bound C cover small P sound w best) hy.2

theorem system_all (hm : G.Feasible M) (hn : n < k) :
    G.Conditions M (G.system k M) :=
  G.system_cover hm univ (fun _ => .inl (mem_univ _)) (by simpa using hn)

theorem system_exact (hm : G.Feasible M) (hn : n < k) :
    Exact G.family M (G.cone M (G.system k M)) :=
  exact_at ((G.mem_family _).mpr hm) (G.system_all hm hn)

theorem decrease_budget {j : ℕ} (hj : 0 < j) (le : j ≤ k) {y : Vec m}
    (hy : G.cone M (G.system k M) y) : G.cone M (G.system j M) y := by
  let D := G.starSpec (G.Screen M)
  obtain ⟨p,hp,eq⟩ := (projects_iff D M k (hj.trans_le le) y).mp hy.2
  exact ⟨hy.1,(projects_iff D M j hj y).mpr ⟨p,
    ⟨fun s h => hp.nonneg s (h.trans le), fun s h => hp.sound s (h.trans le),
      fun s h => hp.step s (h.trans_le le)⟩,eq⟩⟩

end TriangleFree.Graph
