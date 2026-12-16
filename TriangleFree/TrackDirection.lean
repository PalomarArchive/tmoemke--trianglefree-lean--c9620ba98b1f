-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackPlace
public import TriangleFree.SpanEnvelope

@[expose] public section

/-! Orient every edge in the book's envelope by its two distinct signed
ends. A dormant or irrelevant edge contributes an isolated loop. -/
namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T U V : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {D : BookTrack n m}

variable {i u w : Fin n} {j : Fin m}
    (same : ∀ i, H.edge i = G.edge (ι i)) (plan : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange)
    (c : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)


noncomputable def endpoint (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n k) (e : ↥(P.treeEdges T)) (s : ℤ)
    (j : Fin m) : Fin (n+n) :=
  if j ∈ P.envelope e.val ∧ M (ι j) ≠ reported x (ι j) then
    if h : ∃ v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅,
        R.signs x v false (trackAt ι j) = s then J.location ι R Z x e h.choose j
    else firstPort (H.edge e.val).1
  else firstPort (H.edge e.val).1

def pulse {n : ℕ} (p q t : Fin n) : ℤ := Trails.below {t} {q} - Trails.below {t} {p}

noncomputable def edgeTerm (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n k) (e : ↥(P.treeEdges T)) (p : Fin (n+n)) (j : Fin m) : ℤ :=
  pulse (J.endpoint ι R Z x e 1 j) (J.endpoint ι R Z x e (-1) j) p

theorem pulse_formula {d : ℕ} (p q t : Fin d) :
    pulse p q t = (if q = t then 1 else 0) - (if p = t then 1 else 0) := by
  simp [pulse,Trails.below]

theorem edgeTerm_zero (J : P.BookGates T own a b) (R : G.TurnRule M) (Z : J.panel.State)
    (off : ¬ (j ∈ P.envelope e.val ∧ M (ι j) ≠ reported x (ι j))) (p : Fin (n+n)) :
    J.edgeTerm ι R Z x e p j = 0 := by
  rw [edgeTerm,pulse,endpoint,endpoint,ite_eq_right off,ite_eq_right off,sub_self]

include c ok
theorem endpoint_at (J : P.BookGates T own a b) (Z : J.panel.State)
    (mem : j ∈ P.envelope e.val)
    (seen : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅)
    {s : ℤ} (ne : s ≠ 0) (eq : R.signs x v false (trackAt ι j) = s) :
    J.endpoint ι R Z x e s j = J.location ι R Z x e v j := by
  have act := ((G.star_changed (c.coherence ok) c.legal (answer_mem (c.queried seen)) M
    (ι j)).mp (fun h => ne (eq.symm.trans ((R.size c ok seen false (trackAt ι j)).2 h)))).2
  have ex : ∃ w ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅,
        R.signs x w false (trackAt ι j) = s := ⟨v,seen,eq⟩
  rw [endpoint,ite_eq_left (And.intro mem act),dite_eq_left ex,
    unique_end c ok ex.choose_spec.1 seen ne ex.choose_spec.2 eq]

theorem located (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M) (Z : J.panel.State) :
    Located R ι x (P.bookSites T (.inl e)) ∅ (J.endpoint ι R Z x e 1)
      (J.endpoint ι R Z x e (-1)) (P.envelope e.val) (J.location ι R Z x e) :=
  ⟨fun _ h _ hv eq => J.endpoint_at c ok Z h hv (by decide) eq,
    fun _ h _ hv eq => J.endpoint_at c ok Z h hv (by decide) eq⟩

omit c ok in
theorem center_link (ι : Fin m → Fin k) (base : H.Links e.val i u) (edge : H.Links j i w)
    (same : ∀ t, H.edge t = G.edge (ι t)) (ne : M (ι j) ≠ reported x (ι j)) :
    i ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅ ∧
    w ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅ := by
  have hu : i ∈ P.bookSites T (.inl e) := by
    rcases base with h|h <;> simp [bookSites,h]
  have ren : G.Links (ι j) i w := by unfold Links; rw [← same]; exact edge
  refine ⟨mem_union_left _ (mem_union_left _ hu),mem_union_right _
    (mem_biUnion.mpr ⟨i,hu,G.mem_nearby.mpr ?_⟩)⟩
  rw [unionAdj,ren.paint,ren.paint]
  cases a : M (ι j) <;> cases b : reported x (ι j) <;> simp [a,b] at ne ⊢

include same in
theorem edgeTerm_at (J : P.BookGates T own a b) (R : G.TurnRule M) (Z : J.panel.State)
    (mem : j ∈ P.envelope e.val) (base : H.Links e.val i u) (edge : H.Links j i w)
    (ne : M (ι j) ≠ reported x (ι j)) :
    let s := R.signs x i false (trackAt ι j)
    R.signs x w false (trackAt ι j) = -s ∧
      ∀ p, J.edgeTerm ι R Z x e p j = s * pulse (firstPort i) (J.location ι R Z x e w j) p := by
  obtain ⟨hi,hw⟩ := center_link ι base edge same ne
  have hv : trackHub H e.val i := by rcases base with h|h <;> simp [trackHub,h]
  have opp : R.signs x w false (trackAt ι j) = -R.signs x i false (trackAt ι j) := by
    have link : G.Links (ι j) i w := by unfold Links; rw [← same]; exact edge
    rcases link with h|h
    · have h' := R.signs_edge (i := ι j) ok c c (by rw [h]; exact hi) (by rw [h]; exact hw) false
      rw [h] at h'
      exact (neg_neg _).symm.trans (congrArg Neg.neg h').symm
    have h' := R.signs_edge (i := ι j) ok c c (by rw [h]; exact hw) (by rw [h]; exact hi) false
    rw [h] at h'
    exact h'
  refine ⟨opp,fun p => ?_⟩
  have change := (G.star_changed (c.coherence ok) c.legal (answer_mem (c.queried hi)) M
    (ι j)).mpr ⟨by rw [← same]; exact at_link edge,ne⟩
  rcases (R.size c ok hi false (trackAt ι j)).1 change with pos|neg
  · have nw := opp.trans (congrArg Neg.neg pos)
    rw [edgeTerm,J.endpoint_at c ok Z mem hi (by decide) pos,J.endpoint_at c ok Z mem hw (by decide) nw,
      J.location_hub ι R Z x e hv,pos,one_mul]
  have pw := opp.trans ((congrArg Neg.neg neg).trans (neg_neg _))
  rw [edgeTerm,J.endpoint_at c ok Z mem hw (by decide) pw,J.endpoint_at c ok Z mem hi (by decide) neg,
    J.location_hub ι R Z x e hv,neg,pulse,pulse,neg_one_mul,neg_sub]

end TriangleFree.Forest.Model.BookGates
