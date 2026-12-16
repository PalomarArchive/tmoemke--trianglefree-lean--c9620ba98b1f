-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleRead
public import TriangleFree.DoubleEncode
public import TriangleFree.QueryPoint
public import TriangleFree.VisibleBase

@[expose] public section

/-! A local test for first-copy indecomposability. The queried vertices
reveal all edges touching them. Only edges with two queried endpoints
may change, so all triangles through a changed edge are visible. -/
namespace TriangleFree.Graph
open DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

def innerQuery (s : Finset (Fin n × Star m)) (v : Fin n) : Prop := ∃ a, (v,a) ∈ s

def innerTouch (s : Finset (Fin n × Star m)) (e : Fin m) : Prop :=
  innerQuery s (G.edge e).1 ∨ innerQuery s (G.edge e).2

def innerEdge (s : Finset (Fin n × Star m)) (e : Fin m) : Prop :=
  innerQuery s (G.edge e).1 ∧ innerQuery s (G.edge e).2

noncomputable def innerView (s : Finset (Fin n × Star m)) (X : Word m) : Word m :=
  fun e => if G.innerTouch s e then X e else false

noncomputable def innerPatch (s : Finset (Fin n × Star m)) (X U : Word m) : Word m :=
  fun e => if G.innerTouch s e then U e else X e

def innerRigid (M : Word m) (s : Finset (Fin n × Star m)) : Prop :=
  ∀ U V, G.Feasible U → G.Feasible V → Split (G.innerView s M) (reported s) U V →
    G.degree U = G.degree (G.innerView s M) → G.degree V = G.degree (reported s) →
    (∀ e, ¬ G.innerEdge s e → U e = G.innerView s M e ∧ V e = reported s e) →
    U = G.innerView s M ∨ V = G.innerView s M

variable {s : Finset (Fin n × Star m)} {M N U V : Word m}

theorem innerPatch_out (keep : ∀ e, ¬ G.innerEdge s e → U e = G.innerView s M e)
    (e : Fin m) (h : ¬ G.innerEdge s e) : G.innerPatch s M U e = M e := by
  by_cases t : G.innerTouch s e <;> simp [innerPatch, t, keep e h, innerView]

theorem innerPatch_degree (d : G.degree U = G.degree (G.innerView s M))
    (keep : ∀ e, ¬ G.innerEdge s e → U e = G.innerView s M e) :
    G.degree (G.innerPatch s M U) = G.degree M := by
  funext v
  have bal (e : Fin m) : G.incidence v e * bit (G.innerPatch s M U e) +
      G.incidence v e * bit (G.innerView s M e) =
      G.incidence v e * bit (U e) + G.incidence v e * bit (M e) := by
    by_cases h : G.innerTouch s e
    · simp [innerPatch,innerView,h]
    · have he := keep e (fun he => h (Or.inl he.1))
      rw [he]
      simp [innerPatch,h,add_comm]
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => bal e)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at sum
  change G.degree (G.innerPatch s M U) v + G.degree (G.innerView s M) v =
    G.degree U v + G.degree M v at sum
  linarith [congrFun d v]

theorem innerPatch_feasible (hm : G.Feasible M) (hu : G.Feasible U)
    (d : G.degree U = G.degree (G.innerView s M))
    (keep : ∀ e, ¬ G.innerEdge s e → U e = G.innerView s M e) :
    G.Feasible (G.innerPatch s M U) := by
  refine ⟨by rw [G.innerPatch_degree d keep]; exact hm.1, ?_⟩
  intro i j k ht hi hj
  by_cases t : G.innerTouch s i ∧ G.innerTouch s j ∧ G.innerTouch s k
  · simp only [innerPatch, t.1, t.2.1, t.2.2, ite_true] at hi hj ⊢
    exact hu.2 i j k ht hi hj
  · have hh : ¬ G.innerEdge s i ∧ ¬ G.innerEdge s j ∧ ¬ G.innerEdge s k := by
      obtain ⟨h₁,h₂,h₃⟩ := ht
      simp only [innerEdge,innerTouch,h₁,h₂,h₃] at t ⊢
      grind
    rw [G.innerPatch_out keep i hh.1] at hi
    rw [G.innerPatch_out keep j hh.2.1] at hj
    rw [G.innerPatch_out keep k hh.2.2]
    exact hm.2 i j k ht hi hj

theorem innerPatch_view (keep : ∀ e, ¬ G.innerEdge s e → U e = G.innerView s M e) :
    G.innerView s (G.innerPatch s M U) = U := by
  funext e
  by_cases h : G.innerTouch s e
  · simp [innerView,innerPatch,h]
  · rw [keep e (fun he => h (Or.inl he.1))]
    simp [innerView,h]

theorem innerPatch_split (sp : Split (G.innerView s M) (G.innerView s N) U V) :
    Split M N (G.innerPatch s M U) (G.innerPatch s N V) := by
  intro e
  by_cases h : G.innerTouch s e
  · simpa [innerView,innerPatch,h] using sp e
  · simp [innerPatch,h]

theorem innerView_reported {B : DoubleWord n m} (hB : G.DoubleFeasible B)
    (tags : Fin n → Fin 8 → Fin 3) (r : Query.Reports (G.encodeStar hB tags) s) :
    reported s = G.innerView s (first B) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [reported_iff]
  have mem (v a) (ha : (v,a) ∈ s) :
      i ∈ a.1.val ↔ ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ first B i = true := by
    rw [← r _ _ ha]
    exact G.mem_starEdges _ _ _
  constructor
  · rintro ⟨v,a,ha,hi⟩
    obtain ⟨inc,sel⟩ := (mem v a ha).mp hi
    have t : G.innerTouch s i := by
      rcases inc with rfl | rfl
      · exact .inl ⟨a,ha⟩
      · exact .inr ⟨a,ha⟩
    simpa [innerView,t] using sel
  · intro h
    by_cases t : G.innerTouch s i
    · simp only [innerView,t,ite_true] at h
      rcases t with ⟨a,ha⟩ | ⟨a,ha⟩
      · exact ⟨_,a,ha,(mem _ _ ha).mpr ⟨.inl rfl,h⟩⟩
      · exact ⟨_,a,ha,(mem _ _ ha).mpr ⟨.inr rfl,h⟩⟩
    · simp [innerView,t] at h

theorem innerRigid_encode {B : DoubleWord n m} (hm : G.Feasible M) (hB : G.DoubleFeasible B)
    (rigid : G.Rigid M (first B)) (tags : Fin n → Fin 8 → Fin 3)
    (r : Query.Reports (G.encodeStar hB tags) s) : G.innerRigid M s := by
  unfold innerRigid
  rw [G.innerView_reported hB tags r]
  intro U V hu hv sp du dv keep
  have a (e) (h : ¬ G.innerEdge s e) := (keep e h).1
  have b (e) (h : ¬ G.innerEdge s e) := (keep e h).2
  rcases rigid _ _ (G.innerPatch_feasible hm hu du a) (G.innerPatch_feasible hB.left hv dv b)
    (G.innerPatch_split sp) (G.innerPatch_degree du a) (G.innerPatch_degree dv b) with h | h
  · exact .inl ((G.innerPatch_view a).symm.trans (congrArg (G.innerView s) h))
  · exact .inr ((G.innerPatch_view b).symm.trans (congrArg (G.innerView s) h))

end TriangleFree.Graph
