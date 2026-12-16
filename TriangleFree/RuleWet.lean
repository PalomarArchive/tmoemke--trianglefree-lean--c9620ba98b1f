-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleOrdinary
public import TriangleFree.TrackDirection
public import TriangleFree.SpanCapacity

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Query TurnPath
open scoped Classical
variable {n m k : ℕ} {G : Graph n k} {H : Graph n m} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k} {ι : Fin m → Fin k}
    {R : G.TurnRule M} {x z : Transcript n k}
    {a b v : Fin n} {d i j : Fin m} {own : Fin m → Fin n}
    {J : P.BookGates T own a b} {Z : J.panel.State} {e : ↥(P.treeEdges T)}


variable (J : P.BookGates T own a b) (ι : Fin m → Fin k)
    (R : G.TurnRule M) (Z : J.panel.State)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z)
    (ok : G.Admissible M z) (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)

def wetStep (x : Transcript n k) (e : ↥(P.treeEdges T)) (i j : Fin m) : Prop :=
  ∃ v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅,
    Pass P T e.val ι R x v i j ∧ R.signs x v false (trackAt ι i) = -1 ∧
    R.signs x v false (trackAt ι j) = 1 ∧ J.location ι R Z x e v i = J.location ι R Z x e v j

include inj read ok in
theorem wetPartial : Partial (J.wetStep ι R Z x e) := by
  constructor
  · rintro i j b ⟨u,hu,p,a,_⟩ ⟨v,hv,q,c,_⟩
    obtain rfl := unique_end read ok hu hv (by decide) a c
    exact p.unique inj q
  rintro i j b ⟨u,hu,p,_,a,_⟩ ⟨v,hv,q,_,c,_⟩
  obtain rfl := unique_end read ok hu hv (by decide) a c
  exact p.reverse.unique inj q.reverse

/-- At every nondry missing edge use the physical turns at the hubs
and external tips and opposite signs at internal tips. -/
noncomputable def wetTrack (inj : Function.Injective ι)
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z) :
    BookTrack n m where
  f := J.endpoint ι R Z x e 1
  g := J.endpoint ι R Z x e (-1)
  step := J.wetStep ι R Z x e
  regular := J.wetPartial ι R Z inj read ok
  join := by
    rintro i j ⟨v,hv,p,neg,pos,eq⟩
    rw [J.endpoint_at read ok Z p.1 hv (by decide) neg,
      J.endpoint_at read ok Z p.2.1 hv (by decide) pos,eq]

variable {ι}
theorem wet_pair (seen : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅)
    (p : Pass P T e.val ι R x v i j)
    (unit : R.signs x v false (trackAt ι i) = 1 ∨ R.signs x v false (trackAt ι i) = -1)
    (op : R.signs x v false (trackAt ι j) = -R.signs x v false (trackAt ι i))
    (eq : J.location ι R Z x e v i = J.location ι R Z x e v j) :
    (J.wetTrack ι R Z inj read ok).index i = (J.wetTrack ι R Z inj read ok).index j := by
  rcases unit with pos|neg
  · exact (tag_step (S := J.wetStep ι R Z x e) (i := j) (j := i)
      ⟨v,seen,p.reverse,op.trans (congrArg Neg.neg pos),pos,eq.symm⟩).symm
  exact tag_step (S := J.wetStep ι R Z x e) (i := i) (j := j)
    ⟨v,seen,p,neg,op.trans ((congrArg Neg.neg neg).trans (neg_neg _)),eq⟩

include same hm in
theorem wet_physical (seen : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅)
    (hi : i ∈ P.envelope e.val) (hj : j ∈ P.envelope e.val)
    (change : G.slots (G.double M) false v (trackAt ι i) ≠
      starSlots (answer x v) false (trackAt ι i))
    (turn : R.turns x v false (trackAt ι i) = trackAt ι j)
    (eq : R.turns x v false (trackAt ι j) = trackAt ι i →
      J.location ι R Z x e v i = J.location ι R Z x e v j) :
    (J.wetTrack ι R Z inj read ok).index i = (J.wetTrack ι R Z inj read ok).index j := by
  obtain ⟨p,q,rev,op⟩ := (R.motion hm read ok seen false).1.turn _ change
  rw [turn] at p q rev op
  have act (r) (ch : G.slots (G.double M) false v (trackAt ι r) ≠
      starSlots (answer x v) false (trackAt ι r)) : AtSite H r v := by
    rw [AtSite,same]
    exact ((G.star_changed (read.coherence ok) read.legal (answer_mem (read.queried seen)) M
      (ι r)).mp ch).1
  have ne : i ≠ j := by
    rintro rfl
    exact change p
  have pass : Pass P T e.val ι R x v i j :=
    ⟨hi,hj,act i change,act j (by rw [p,q]; exact change.symm),ne,fun _ => ⟨turn,rev⟩⟩
  exact J.wet_pair R Z inj read ok seen pass
    ((R.size read ok seen false (trackAt ι i)).1 change) op (eq rev)

include same hm in
theorem wet_held : P.HeldAt e.val ι R x (J.wetTrack ι R Z inj read ok).index := by
  intro v hv i hi j hj change turn
  have seen : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅ :=
    mem_union_left _ (mem_union_left _ (mem_insert.mpr (hv.imp_right mem_singleton.mpr)))
  exact J.wet_physical R Z inj same hm read ok seen hi hj change turn
    (fun _ => (J.location_hub ι R Z x e hv i).trans (J.location_hub ι R Z x e hv j).symm)

include same hm in
theorem wet_tips :
    ∀ v ∉ T, ∀ i ∈ P.bookSpokes T (fun _ => true) e.val,
    ∀ j ∈ P.bookSpokes T (fun _ => true) e.val,
      G.slots (G.double M) false v (trackAt ι i) ≠ starSlots (answer x v) false (trackAt ι i) →
      R.turns x v false (trackAt ι i) = trackAt ι j →
      (J.wetTrack ι R Z inj read ok).index i = (J.wetTrack ι R Z inj read ok).index j := by
  intro v out i hi j hj change turn
  have seen : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅ := by
    by_contra off
    exact change (J.tipSlot_off same e out (Subset.refl x) read.legal off _
      (mem_image_of_mem _ hi))
  apply J.wet_physical R Z inj same hm read ok seen (spoke_envelope hi) (spoke_envelope hj)
    change turn
  intro rev
  have hit : trackAt ι i ∈ J.tipGroup ι e := mem_image_of_mem _ hi
  have hit' : trackAt ι j ∈ J.tipGroup ι e := mem_image_of_mem _ hj
  rw [J.location_out ι R Z x e out,J.location_out ι R Z x e out]
  simp only [LocalTurn.trackSlot,turn,rev,ite_eq_left hit,ite_eq_left hit']

end TriangleFree.Forest.Model.BookGates
