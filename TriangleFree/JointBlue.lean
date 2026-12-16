-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointBlocked
public import TriangleFree.JointSize
public import TriangleFree.TrackDirection
public import TriangleFree.DarkTransfer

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
open TurnPath
variable {e : ↥(P.treeEdges T)} {h c : Fin m}
    {f g : Fin m → Fin (n+n)} {A : Finset (Fin m)}
    (p : Located R ι x (P.bookSites T (.inl e)) ∅ f g (P.envelope e.val) (J.location ι R Z x e))
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z)
    (ok : G.Admissible M z) (l : P.Laws)
include p same l

theorem Located.blue_separation
    (src : Set.InjOn (linkTrack R ι f g (fun v _ _ => v ∉ T) inj read ok).src A)
    (dst : Set.InjOn (linkTrack R ι f g (fun v _ _ => v ∉ T) inj read ok).dst A)
    (send : P.BlueSend T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) h e.val K) :
    let X := blend (M ∘ ι) (reported x ∘ ι)
      (linkTrack R ι f g (fun v _ _ => v ∉ T) inj read ok).index A
    X e.val = true → X (P.chordOf T K) = false := by
  have ch := (P.chordOf_spec l (mem_routed.mp send.routed.1).1).1
  obtain ⟨hk,hh,he,_,_,old,new,_,w,u,v,c,F,off,on,agree⟩ := send
  have chord : P.ChordAt T K c := ⟨_,_,_,_,_,F,hh,he⟩
  have ne : M (ι e.val) ≠ reported x (ι e.val) := by
    exact fun eq => Bool.false_ne_true (old.symm.trans (eq.trans new))
  have seen := (center_link ι F.H.symm F.H.symm same ne).1
  have unit := joint_unit (R := R) same read ok seen (at_link F.H.symm) ne
  have nz : R.signs x u false (trackAt ι e.val) ≠ 0 := by
    unfold trackAt
    intro hz
    simp [hz] at unit
  let D := linkTrack R ι f g (fun v _ _ => v ∉ T) inj read ok
  have here : trackHub H e.val u := (at_link F.H.symm).imp Eq.symm Eq.symm
  have em : e.val ∈ P.envelope e.val := mem_envelope.mpr (.inl rfl)
  have cm : c ∈ P.envelope e.val := mem_envelope.mpr (.inr ⟨K,hk,F.turn.mem,F.mem⟩)
  have inside := (F.inside hh he).2.1
  dsimp only
  rw [← chord.unique l ch]
  intro hx
  have take : D.index e.val ∈ A := by
    by_contra miss
    rw [blend,ite_eq_right miss,old] at hx
    contradiction
  have avoid : D.index c ∉ A :=
    p.apart read ok inj src dst seen seen em cm (fun eq => chord.not_tree l (eq ▸ he))
      nz (Eq.symm agree) (fun _ out => out inside) (fun _ out => out inside)
      (by rw [J.location_hub ι R Z x e here,J.location_hub ι R Z x e here]) take
  rw [blend,ite_eq_right avoid,off]

end BookGates

end TriangleFree.Forest.Model
