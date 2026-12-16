-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackTerms

@[expose] public section

/-! All edge contributions match the actual book and vertex readers.
The construction allows arbitrary exclusions of turns at the hubs
and centered tips while keeping the internal leaf-tip joins. -/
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


variable (J : P.BookGates T own a b) (R : G.TurnRule M) (Z : J.panel.State)
include same plan l ev c ok

theorem matches_all (j : Fin m) : J.Matches R Z ι x e j := by
  by_cases active : j ∈ P.envelope e.val ∧ M (ι j) ≠ reported x (ι j)
  case neg =>
    refine J.matches_flat same c ok R Z (J.edgeTerm_zero R Z active) ?_
      (fun _ _ h => active ⟨h.1,h.2.2⟩)
    intro v
    by_cases mem : j ∈ P.envelope e.val
    · have off : M (ι j) = reported x (ι j) := by_contra fun ne => active ⟨mem,ne⟩
      exact hubTerm_zero same c ok (mem_union_left _ (mem_union_left _ (mem_insert_self ..)))
        (mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))) off
    exact unused_hub l e R (.inl mem)
  obtain ⟨mem,ne⟩ := active
  by_cases base : j = e.val
  · subst j
    have link := H.links_edge e.val
    obtain ⟨opp,flow⟩ := J.edgeTerm_at same c ok R Z mem link link ne
    refine J.matches_across same c ok R Z link link (mem_treeEdges.mp e.property).2.2 ?_
      (hubTerm_base l e.property link) ?_
    · intro p
      rw [flow,J.location_hub ι R Z x e (.inr rfl)]
    rw [hubTerm_base l e.property link.symm]
    exact (congrArg Neg.neg opp).trans (neg_neg _)
  obtain ⟨i,u,w,link,edge,wu,kind⟩ := classify_edge plan l ev mem base
  rcases kind with ⟨out,spoke⟩|⟨hw,tree⟩|⟨hw,non,rt⟩
  · obtain ⟨hi,hu⟩ := plan.hubTerm_spoke (ι := ι) (R := R) (x := x) l ev
      e.property link edge out spoke
    exact J.matches_leaf same c ok R Z link edge out spoke ne hi hu
  · obtain ⟨_,flow⟩ := J.edgeTerm_at same c ok R Z mem link edge ne
    refine J.matches_flat same c ok R Z ?_ (fun _ => unused_hub l e R (.inr ⟨tree,base⟩)) ?_
    · intro p
      rw [flow,J.location_other ι R Z x link edge wu hw,ite_eq_left tree,pulse_sync,mul_zero]
    intro v out h
    obtain ⟨hi,hj⟩ := (link_treeEdges edge (mem_treeEdges.mp tree).1).mp tree
    rcases site_ends edge h.2.1 with rfl|rfl <;> contradiction
  have seen : u ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅ := by
    refine mem_union_left _ (mem_union_left _ ?_)
    rcases link with h|h <;> simp [bookSites,h]
  obtain ⟨hi,hu⟩ := hubTerm_chord (R := R) l same c ok e.property link edge hw rt seen
  obtain ⟨_,flow⟩ := J.edgeTerm_at same c ok R Z mem link edge ne
  refine J.matches_across same c ok R Z link edge hw ?_ hi hu
  intro p
  rw [flow,J.location_other ι R Z x link edge wu hw,ite_eq_right non]

theorem traces_of_endpoints (f : D.f = J.endpoint ι R Z x e 1)
    (g : D.g = J.endpoint ι R Z x e (-1))
    (pair : ∀ v ∉ T, ∀ i ∈ P.bookSpokes T (fun _ => true) e.val,
      ∀ j ∈ P.bookSpokes T (fun _ => true) e.val,
      G.slots (G.double M) false v (trackAt ι i) ≠ starSlots (answer x v) false (trackAt ι i) →
      R.turns x v false (trackAt ι i) = trackAt ι j → D.index i = D.index j) :
    J.Traces ι R Z x e D := by
  have edge (p j) : D.term p j = J.edgeTerm ι R Z x e p j := by
    rw [BookTrack.term,f,g]; rfl
  have h := J.matches_all same plan l ev c ok R Z
  exact ⟨fun v hv j => (edge _ _).trans ((h j).left v hv),
    fun v hv j => (edge _ _).trans ((h j).right v hv),
    fun v hv b j => (edge _ _).trans ((h j).tips v hv b),pair⟩

theorem traces_link (inj : Function.Injective ι) (hm : G.Feasible M)
    (allow : Fin n → Fin m → Fin m → Prop) (tips : ∀ v ∉ T, ∀ i j, allow v i j) :
    J.Traces ι R Z x e (linkTrack R ι (J.endpoint ι R Z x e 1) (J.endpoint ι R Z x e (-1))
      allow inj c ok) := by
  refine J.traces_of_endpoints same plan l ev c ok R Z rfl rfl ?_
  intro v hv i hi j hj change turn
  have loc := J.located c ok ι R Z
  refine loc.tip_pair inj same hm ok J c hv hi hj change turn ?_
  intro seen _ _ _ _
  refine ⟨spoke_envelope hi,spoke_envelope hj,tips v hv i j,tips v hv j i,?_⟩
  have rev := (R.motion hm c ok seen false).1.turn _ change
  have inv := rev.2.2.1
  rw [turn] at inv
  have a : R.turns x v false (trackAt ι i) ∈ J.tipGroup ι e := by
    rw [turn]; exact mem_image_of_mem _ hj
  have b : R.turns x v false (trackAt ι j) ∈ J.tipGroup ι e := by
    rw [inv]; exact mem_image_of_mem _ hi
  rw [J.location_out ι R Z x e hv,J.location_out ι R Z x e hv,trackSlot,trackSlot,
    ite_eq_left a,ite_eq_left b]

end TriangleFree.Forest.Model.BookGates
