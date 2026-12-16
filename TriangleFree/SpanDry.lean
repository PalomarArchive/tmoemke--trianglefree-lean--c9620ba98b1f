-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightRoom
public import TriangleFree.FoldPlayable
public import TriangleFree.TrackReady
public import TriangleFree.JointBlocked
public import TriangleFree.JointSize

@[expose] public section

/-! A selected chord and two spokes on a previously empty book would
need three exposed ends at the same port. A simple selection of trails
only has room for one start and one finish there. -/
namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b u v w : Fin n} {S T : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d c f : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {K : H.Page} {D : BookTrack n m} {A : Finset (Fin m)}
    {Q : H.StepRule ι M (P.removed T)} {X : Word m}

theorem dry_limit (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (same : ∀ i, H.edge i = G.edge (ι i))
    (dry : P.Dry T (M ∘ ι) e.val)
    (src : Set.InjOn D.src A) (dst : Set.InjOn D.dst A)
    (change : ∀ j, (M ∘ ι) j ≠ true → X j = true →
      D.index j ∈ A ∧ M (ι j) ≠ reported x (ι j))
    (ex : ∀ i ∈ T, i ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅ →
      ∀ j ∈ P.envelope e.val, AtSite H j i → M (ι j) ≠ reported x (ι j) →
        D.Exposed (J.location ι R Z x e i j) j)
    (F : Frame K w u v c e.val f) (hk : K ∈ P.T)
    (hf : f ∈ P.treeEdges T) (sel : X c = true) :
    (P.fan T X e.val w).card ≤ 1 := by
  obtain ⟨hw,hu,_⟩ := F.inside e.property hf
  have ch : K ∈ P.chords T X :=
    mem_chords.mpr ⟨hk,_,_,_,_,_,_,F,e.property,hf,sel⟩
  have atC : P.ChordAt T K c := ⟨w,u,v,e.val,f,F,e.property,hf⟩
  have eq : P.chordOf T K = c := (P.chordOf_spec l ch).1.unique l atC
  have old : (M ∘ ι) c ≠ true := by
    intro on
    have mem : K ∈ P.routed T (M ∘ ι) e.val :=
      mem_routed.mpr ⟨mem_chords.mpr ⟨hk,_,_,_,_,_,_,F,e.property,hf,on⟩,F.swap.mem⟩
    exact notMem_empty K (dry.1 ▸ mem)
  obtain ⟨ac,nc⟩ := change c old sel
  have ec := ex u hu (center_link ι F.F.symm F.E.symm same nc).2 c
    (mem_envelope.mpr (.inr ⟨K,hk,F.swap.mem,F.mem⟩)) (at_link F.E) nc
  rw [J.location_other ι R Z x F.F.symm F.E.symm F.H.ne.symm hu,ite_eq_right (atC.not_tree l)] at ec
  have hub : trackHub H e.val w := (at_link F.F).imp Eq.symm Eq.symm
  have spoke (L : H.Page) (hL : L ∈ P.fan T X e.val w) :
      D.index (spokeId e.val w L) ∈ A ∧ D.Exposed (firstPort w) (spokeId e.val w L) := by
    obtain ⟨ht,y,out,_,_,j,B,on⟩ := mem_fan.mp hL
    have off : (M ∘ ι) j ≠ true := by
      intro active
      have mem : L ∈ P.fan T (M ∘ ι) e.val w := B.fan_iff.mpr ⟨ht,out,active⟩
      exact notMem_empty L (dry.2 _ _ F.F ▸ mem)
    obtain ⟨aj,nj⟩ := change j off on
    have ej := ex w hw (center_link ι F.F B.H.symm same nj).1 j
      (mem_envelope.mpr (.inr ⟨L,ht,B.mem,B.turn.mem⟩)) (at_link B.H.symm) nj
    rw [B.spoke_id,← J.location_hub ι R Z x e hub j]
    exact ⟨aj,ej⟩
  by_contra! big
  obtain ⟨L,hL,I,hI,ne⟩ := one_lt_card.mp big
  obtain ⟨aL,eL⟩ := spoke L hL
  obtain ⟨aI,eI⟩ := spoke I hI
  refine D.exposed_limit src dst ac aL aI ?_ ?_ ?_ ec eL eI
  · rw [← eq]; exact P.chord_ne_spoke l ch hL
  · rw [← eq]; exact P.chord_ne_spoke l ch hI
  exact fun h => ne (plan.spoke_inj l ev e.property e.property hL hI h).2.2

theorem playable_dark_dry
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z)
    (ok : G.Admissible M z)
    (off : M (ι e.val) = false) (miss : reported x (ι e.val) = false)
    (dry : P.Dry T (M ∘ ι) e.val) :
    J.Playable ι R Q Z x e := by
  let allow : Fin n → Fin m → Fin m → Prop := fun i _ _ => i ∉ T
  let B := linkTrack R ι (J.endpoint ι R Z x e 1) (J.endpoint ι R Z x e (-1)) allow inj read ok
  have trace : J.Traces ι R Z x e B :=
    J.traces_link same plan l ev read ok R Z inj hm allow (fun _ out _ _ => out)
  refine ⟨B,trace,?_⟩
  intro A _ _ src dst
  let X := blend (M ∘ ι) (reported x ∘ ι) B.index A
  have mix (i) : X i = (M ∘ ι) i ∨ X i = (reported x ∘ ι) i := by
    unfold X blend
    split <;> simp
  have sub (i) (hi : X i = true) : tint (M ∘ ι) (reported x ∘ ι) i = true := by
    apply Bool.or_eq_true_iff.mpr
    rcases mix i with eq|eq
    · exact .inl (eq.symm.trans hi)
    exact .inr (eq.symm.trans hi)
  have dark : tint (M ∘ ι) (reported x ∘ ι) e.val ≠ true := by simp [tint,off,miss]
  refine ⟨?_,plan.dry_room l ev e.property (feasible_pull inj same read.feasible).1 off dry sub⟩
  rw [HybridTest,ite_eq_right dark]
  refine ⟨mix,fun wet => (wet dry).elim,?_,fun wet => (wet dry).elim⟩
  have change (j) (old : (M ∘ ι) j ≠ true) (sel : X j = true) :
      B.index j ∈ A ∧ M (ι j) ≠ reported x (ι j) := by
    unfold X blend at sel
    split at sel
    · exact ⟨by assumption,fun eq => old (eq.trans sel)⟩
    exact (old sel).elim
  have ex (i) (hi : i ∈ T) (seen : i ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅)
      (j) (active : j ∈ P.envelope e.val) (hit : AtSite H j i)
      (ne : M (ι j) ≠ reported x (ι j)) : B.Exposed (J.location ι R Z x e i j) j := by
    have unit : |R.signs x i false (trackAt ι j)| = 1 := joint_unit same read ok seen hit ne
    refine (J.located read ok ι R Z).exposed read ok inj seen active ?_ (fun _ out => out hi)
    intro eq
    simp [eq] at unit
  intro _ K w u v c f F hk hf sel
  exact dry_limit plan l ev same dry src dst change ex F hk hf sel

end TriangleFree.Forest.Model.BookGates
