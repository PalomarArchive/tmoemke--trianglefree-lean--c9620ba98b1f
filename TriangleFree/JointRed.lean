-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointBlue

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

namespace BookGates
variable {e : ↥(P.treeEdges T)} {h c : Fin m}
theorem location_chord (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n k) (l : P.Laws) (hh : h ∈ P.treeEdges T)
    (F : Frame K w u v c h e.val) :
    J.location ι R Z x e v c = firstPort w := by
  have chord : P.ChordAt T K c := ⟨_,_,_,_,_,F,hh,e.property⟩
  have diff := chord.not_tree l
  have inside := (F.inside hh e.property).2.2
  have miss : ¬AtSite H c w :=
    fun ht => (site_ends F.E ht).elim F.H.ne F.F.ne
  have notH : ¬trackHub H e.val v :=
    fun ht => (site_ends F.H (ht.imp Eq.symm Eq.symm)).elim F.F.ne.symm F.E.ne.symm
  have yes := at_link F.E
  rw [location,ite_eq_left inside,ite_eq_right notH]
  rcases F.H with hit|hit <;> simp [hit,miss,diff,yes]

end BookGates
namespace BookGates
open TurnPath
variable {e : ↥(P.treeEdges T)} {h c : Fin m}
    {f g : Fin m → Fin (n+n)} {A : Finset (Fin m)}
    (p : Located R ι x (P.bookSites T (.inl e)) ∅ f g (P.envelope e.val) (J.location ι R Z x e))
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z)
    (ok : G.Admissible M z) (l : P.Laws)
include p same l

theorem Located.red_separation
    (src : Set.InjOn (linkTrack R ι f g (fun y _ _ => y ∉ T ∨ y = u) inj read ok).src A)
    (dst : Set.InjOn (linkTrack R ι f g (fun y _ _ => y ∉ T ∨ y = u) inj read ok).dst A)
    (send : P.RedSend T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) h e.val K)
    (F : Frame K w u v c h e.val) :
    let X := blend (M ∘ ι) (reported x ∘ ι)
      (linkTrack R ι f g (fun y _ _ => y ∉ T ∨ y = u) inj read ok).index A
    X e.val = false → X (P.chordOf T K) = true := by
  have ch := (P.chordOf_spec l (mem_routed.mp send.routed.1).1).1
  obtain ⟨hk,hh,he,_,_,old,new,w',u',v',t,F',on,_,cond⟩ := send
  have chord : P.ChordAt T K c := ⟨_,_,_,_,_,F,hh,he⟩
  have chord' : P.ChordAt T K t := ⟨_,_,_,_,_,F',hh,he⟩
  obtain rfl := chord.unique l chord'
  have uu : u = u' := by
    rcases F.H.cases_ends F'.H with ⟨_,r⟩|⟨r,_⟩
    · exact r
    have hit := at_link F'.E
    rw [← r] at hit
    exact ((site_ends F.E hit).elim F.H.ne F.F.ne).elim
  subst u'
  dsimp only
  rw [← chord.unique l ch]
  intro hx
  rcases cond with common|agree
  · rw [blend]
    split <;> assumption
  by_cases common : (reported x ∘ ι) c = true
  · rw [blend]
    split <;> assumption
  have ne : M (ι e.val) ≠ reported x (ι e.val) :=
    fun eq => Ne.symm Bool.false_ne_true (old.symm.trans (eq.trans new))
  have nc : M (ι c) ≠ reported x (ι c) :=
    fun eq => common (eq.symm.trans on)
  have seen := (center_link ι F.H F.H same ne).1
  have seen' := (center_link ι F.H.symm F.E same nc).2
  have unit := joint_unit (R := R) same read ok seen (at_link F.H) ne
  have nz : R.signs x w false (trackAt ι e.val) ≠ 0 := by
    unfold trackAt
    intro hz
    simp [hz] at unit
  let D := linkTrack R ι f g (fun y _ _ => y ∉ T ∨ y = u) inj read ok
  have here : trackHub H e.val w := (at_link F.H).imp Eq.symm Eq.symm
  have em : e.val ∈ P.envelope e.val := mem_envelope.mpr (.inl rfl)
  have cm : c ∈ P.envelope e.val := mem_envelope.mpr (.inr ⟨K,hk,F.turn.mem,F.mem⟩)
  obtain ⟨hw,_,hv⟩ := F.inside hh he
  have both : R.signs x w false (trackAt ι e.val) = R.signs x v false (trackAt ι c) := by
    rw [(J.edgeTerm_at (R := R) same read ok Z em F.H.symm F.H.symm ne).1,
      (J.edgeTerm_at (R := R) same read ok Z cm F.H.symm F.E nc).1]
    exact congrArg Neg.neg (Eq.symm agree)
  have take : D.index e.val ∈ A := by
    by_contra miss
    rw [blend,ite_eq_right miss,old] at hx
    contradiction
  have avoid : D.index c ∉ A :=
    p.apart read ok inj src dst seen seen' em cm (fun eq => chord.not_tree l (eq ▸ he))
      nz both (fun _ out => out.elim (fun h => h hw) F.H.ne)
      (fun _ out => out.elim (fun h => h hv) F.E.ne.symm)
      (by rw [J.location_hub ι R Z x e here,J.location_chord ι R Z x l hh F]) take
  rw [blend,ite_eq_right avoid,on]

end BookGates

end TriangleFree.Forest.Model
