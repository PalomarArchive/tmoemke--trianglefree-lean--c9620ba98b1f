-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleTrack
public import TriangleFree.SpanJoint

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Query TurnPath
open scoped Classical
variable {n m k : ℕ} {G : Graph n k} {H : Graph n m} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {a b : Fin n} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {R : G.TurnRule M} {x z : Transcript n k}
    {U V : Finset (Fin n)} {i j : Fin m} {u v : Fin n}
    {f g : Fin m → Fin (n+n)} {allow : Fin n → Fin m → Fin m → Prop}
    {active : Finset (Fin m)} {loc : Fin n → Fin m → Fin (n+n)}
    {e : ↥(P.treeEdges T)}

structure Located (R : G.TurnRule M) (ι : Fin m → Fin k) (x : Transcript n k)
    (U V : Finset (Fin n)) (f g : Fin m → Fin (n+n))
    (active : Finset (Fin m)) (loc : Fin n → Fin m → Fin (n+n)) : Prop where
  src : ∀ i ∈ active, ∀ v ∈ G.centers M (reported x) U V,
    R.signs x v false (trackAt ι i) = 1 → f i = loc v i
  dst : ∀ i ∈ active, ∀ v ∈ G.centers M (reported x) U V,
    R.signs x v false (trackAt ι i) = -1 → g i = loc v i

variable (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (read : G.Completed M U V x z) (ok : G.Admissible M z)

include hm in
theorem Located.pair (w : Located R ι x U V f g active loc)
    (hv : v ∈ G.centers M (reported x) U V)
    (change : G.slots (G.double M) false v (trackAt ι i) ≠
      starSlots (answer x v) false (trackAt ι i))
    (turn : R.turns x v false (trackAt ι i) = trackAt ι j)
    (hi : i ∈ active) (hj : j ∈ active) (a : allow v i j) (b : allow v j i)
    (eq : loc v i = loc v j) :
    (linkTrack R ι f g allow inj read ok).index i =
      (linkTrack R ι f g allow inj read ok).index j :=
  linkTrack_pair R ι f g allow inj read ok hm hv change turn a b
    (fun neg pos => (w.dst i hi v hv neg).trans (eq.trans (w.src j hj v hv pos).symm))
    (fun neg pos => (w.dst j hj v hv neg).trans (eq.symm.trans (w.src i hi v hv pos).symm))

include hm same in
theorem Located.tip_pair
    (J : P.BookGates T own a b) (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z)
    (w : Located R ι x (P.bookSites T (.inl e)) ∅ f g active loc)
    (out : v ∉ T) (hi : i ∈ P.bookSpokes T (fun _ => true) e.val)
    (_hj : j ∈ P.bookSpokes T (fun _ => true) e.val)
    (change : G.slots (G.double M) false v (trackAt ι i) ≠
      starSlots (answer x v) false (trackAt ι i))
    (turn : R.turns x v false (trackAt ι i) = trackAt ι j)
    (shape : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅ →
      AtSite H i v → AtSite H j v → M (ι i) ≠ reported x (ι i) → M (ι j) ≠ reported x (ι j) →
      i ∈ active ∧ j ∈ active ∧ allow v i j ∧ allow v j i ∧ loc v i = loc v j) :
    (linkTrack R ι f g allow inj read ok).index i =
      (linkTrack R ι f g allow inj read ok).index j := by
  have seen : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅ := by
    by_contra off
    exact change (J.tipSlot_off same e out (Subset.refl x) read.legal off _
      (mem_image_of_mem _ hi))
  have ch (q : Fin m) (act : G.slots (G.double M) false v (trackAt ι q) ≠
      starSlots (answer x v) false (trackAt ι q)) :
      AtSite H q v ∧ M (ι q) ≠ reported x (ι q) := by
    rw [AtSite,same]
    exact (G.star_changed (read.coherence ok) read.legal (answer_mem (read.queried seen)) M
      (ι q)).mp act
  obtain ⟨p,q,_⟩ := (R.motion hm read ok seen false).1.turn _ change
  rw [turn] at p q
  obtain ⟨hit,diff⟩ := ch i change
  obtain ⟨hit',diff'⟩ := ch j (by rw [p,q]; exact change.symm)
  obtain ⟨a,b,c,d,eq⟩ := shape seen hit hit' diff diff'
  exact w.pair inj hm read ok seen change turn a b c d eq

include hm same in
omit [Fintype β] in
theorem Located.joined (w : Located R ι x U V f g active loc)
    {r : Fin m} (hl : (H.edge r).1 ∈ U) (hr : (H.edge r).2 ∈ U)
    (shape : ∀ K ∈ P.T, r ∈ K.val → (∀ i ∈ K.val, tint (M ∘ ι) (reported x ∘ ι) i = true) →
      ∀ v i j, i ∈ K.val → j ∈ K.val → AtSite H i v → AtSite H j v →
        Opposite (M ∘ ι) (reported x ∘ ι) i j →
        R.turns x v false (trackAt ι i) = trackAt ι j →
        i ∈ active ∧ j ∈ active ∧ allow v i j ∧ allow v j i ∧ loc v i = loc v j) :
    P.Joined r ι R x (linkTrack R ι f g allow inj read ok).index := by
  intro K hk he vis v i j hi hj hit hit' op turn
  obtain ⟨a,b,c,d,eq⟩ := shape K hk he vis v i j hi hj hit hit' op turn
  have hv := chart_sites same hl hr he vis V (hit.elim
    (fun h => h ▸ (K.sites_of_mem hi).1) (fun h => h ▸ (K.sites_of_mem hi).2))
  have act := (G.star_changed (read.coherence ok) read.legal (answer_mem (read.queried hv)) M
      (ι i)).mpr ⟨by rwa [← same],op.1⟩
  exact w.pair inj hm read ok hv act turn a b c d eq

end TriangleFree.Forest.Model.BookGates
