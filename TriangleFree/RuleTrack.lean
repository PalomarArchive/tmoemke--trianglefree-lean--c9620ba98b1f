-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleTags
public import TriangleFree.TrackPhysical

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Query TurnPath
open scoped Classical
variable {n m k : ℕ} {G : Graph n k}
    {M : Word k} {ι : Fin m → Fin k} {R : G.TurnRule M} {x z : Transcript n k}
    {U V : Finset (Fin n)} {i j : Fin m} {u v : Fin n}

theorem unique_end (read : G.Completed M U V x z) (ok : G.Admissible M z)
    (hu : u ∈ G.centers M (reported x) U V) (hv : v ∈ G.centers M (reported x) U V)
    {t : ℤ} (ne : t ≠ 0) (a : R.signs x u false (trackAt ι i) = t)
    (b : R.signs x v false (trackAt ι i) = t) : u = v := by
  have ends (w) (h : w ∈ G.centers M (reported x) U V)
      (act : R.signs x w false (trackAt ι i) = t) :
      (G.edge (ι i)).1 = w ∨ (G.edge (ι i)).2 = w := by
    refine ((G.star_changed (read.coherence ok) read.legal (answer_mem (read.queried h)) M
      (ι i)).mp ?_).1
    exact fun eq => ne (act.symm.trans ((R.size read ok h false (trackAt ι i)).2 eq))
  rcases ends u hu a with rfl|rfl <;> rcases ends v hv b with rfl|rfl
  · rfl
  · have eq := R.signs_edge (i := ι i) ok read read hu hv false
    unfold trackAt at a b
    omega
  · have eq := R.signs_edge (i := ι i) ok read read hv hu false
    unfold trackAt at a b
    omega
  rfl

variable (R : G.TurnRule M) (ι : Fin m → Fin k)
    (f g : Fin m → Fin (n+n)) (allow : Fin n → Fin m → Fin m → Prop)

/-- Join physical turns only where the two terminal positions agree.
An exclusion can depend on the vertex and both edges. -/
def linkStep (x : Transcript n k) (U V : Finset (Fin n)) (i j : Fin m) : Prop :=
  ∃ v ∈ G.centers M (reported x) U V, allow v i j ∧ allow v j i ∧
    R.signs x v false (trackAt ι i) = -1 ∧ R.signs x v false (trackAt ι j) = 1 ∧
    R.turns x v false (trackAt ι i) = trackAt ι j ∧ R.turns x v false (trackAt ι j) = trackAt ι i ∧
    g i = f j

variable (inj : Function.Injective ι) (read : G.Completed M U V x z) (ok : G.Admissible M z)

include inj read ok in
theorem linkPartial : Partial (linkStep R ι f g allow x U V) := by
  constructor
  · rintro i j b ⟨u,hu,_,_,a,_,p,_⟩ ⟨v,hv,_,_,c,_,q,_⟩
    obtain rfl := unique_end read ok hu hv (by decide) a c
    exact trackAt_inj inj (p.symm.trans q)
  rintro i j b ⟨u,hu,_,_,_,a,_,p,_⟩ ⟨v,hv,_,_,_,c,_,q,_⟩
  obtain rfl := unique_end read ok hu hv (by decide) a c
  exact trackAt_inj inj (p.symm.trans q)

noncomputable def linkTrack (inj : Function.Injective ι)
    (read : G.Completed M U V x z) (ok : G.Admissible M z) : BookTrack n m where
  f := f
  g := g
  step := linkStep R ι f g allow x U V
  regular := linkPartial R ι f g allow inj read ok
  join := by
    rintro i j ⟨_,_,_,_,_,_,_,_,h⟩
    exact h

theorem linkTrack_pair (hm : G.Feasible M)
    (hv : v ∈ G.centers M (reported x) U V)
    (change : G.slots (G.double M) false v (trackAt ι i) ≠
      starSlots (answer x v) false (trackAt ι i))
    (turn : R.turns x v false (trackAt ι i) = trackAt ι j)
    (a : allow v i j) (b : allow v j i)
    (ij : R.signs x v false (trackAt ι i) = -1 → R.signs x v false (trackAt ι j) = 1 → g i = f j)
    (ji : R.signs x v false (trackAt ι j) = -1 → R.signs x v false (trackAt ι i) = 1 → g j = f i) :
    (linkTrack R ι f g allow inj read ok).index i =
      (linkTrack R ι f g allow inj read ok).index j := by
  obtain ⟨_,_,rev,opp⟩ := (R.motion hm read ok hv false).1.turn _ change
  rw [turn] at rev opp
  rcases (R.size read ok hv false (trackAt ι i)).1 change with pos|neg
  · have jneg := opp.trans (congrArg Neg.neg pos)
    exact (tag_step (S := linkStep R ι f g allow x U V) (i := j) (j := i)
      ⟨v,hv,b,a,jneg,pos,rev,turn,ji jneg pos⟩).symm
  have jpos := opp.trans ((congrArg Neg.neg neg).trans (neg_neg _))
  exact tag_step (S := linkStep R ι f g allow x U V) (i := i) (j := j)
    ⟨v,hv,a,b,neg,jpos,turn,rev,ij neg jpos⟩

end TriangleFree.Forest.Model.BookGates
