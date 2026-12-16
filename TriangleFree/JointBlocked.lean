-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointExpose
public import TriangleFree.RuleMap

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
variable {i j : Fin m} {f g : Fin m → Fin (n+n)} {allow : Fin n → Fin m → Fin m → Prop}
    {active : Finset (Fin m)} {loc : Fin n → Fin m → Fin (n+n)}
    {A : Finset (Fin m)}
    (p : Located R ι x U V f g active loc) (read : G.Completed M U V x z)
    (ok : G.Admissible M z) (inj : Function.Injective ι)

include p
theorem Located.start (hv : v ∈ G.centers M (reported x) U V) (hi : i ∈ active)
    (pos : R.signs x v false (trackAt ι i) = 1) (block : ∀ j, ¬ allow v i j) :
    Start (linkTrack R ι f g allow inj read ok).step i ∧ f i = loc v i := by
  refine ⟨?_,p.src i hi v hv pos⟩
  rintro j ⟨u,hu,_,act,_,sign,_⟩
  obtain rfl := unique_end read ok hv hu (by decide) pos sign
  exact block j act

theorem Located.finish (hv : v ∈ G.centers M (reported x) U V) (hi : i ∈ active)
    (neg : R.signs x v false (trackAt ι i) = -1) (block : ∀ j, ¬ allow v i j) :
    Finish (linkTrack R ι f g allow inj read ok).step i ∧ g i = loc v i := by
  refine ⟨?_,p.dst i hi v hv neg⟩
  rintro j ⟨u,hu,act,_,sign,_⟩
  obtain rfl := unique_end read ok hv hu (by decide) neg sign
  exact block j act

theorem Located.exposed (hv : v ∈ G.centers M (reported x) U V) (hi : i ∈ active)
    (ne : R.signs x v false (trackAt ι i) ≠ 0) (block : ∀ j, ¬ allow v i j) :
    (linkTrack R ι f g allow inj read ok).Exposed (loc v i) i := by
  have act := R.size read ok hv false (trackAt ι i)
  rcases act.1 (mt act.2 ne) with pos|neg
  · exact .inl (p.start read ok inj hv hi pos block)
  exact .inr (p.finish read ok inj hv hi neg block)

theorem Located.apart
    (src : Set.InjOn (linkTrack R ι f g allow inj read ok).src A)
    (dst : Set.InjOn (linkTrack R ι f g allow inj read ok).dst A)
    (hv : v ∈ G.centers M (reported x) U V) (hu : u ∈ G.centers M (reported x) U V)
    (hi : i ∈ active) (hj : j ∈ active) (ij : i ≠ j)
    (ne : R.signs x v false (trackAt ι i) ≠ 0)
    (agree : R.signs x v false (trackAt ι i) = R.signs x u false (trackAt ι j))
    (bi : ∀ j, ¬ allow v i j) (bj : ∀ i, ¬ allow u j i) (eq : loc v i = loc u j)
    (a : (linkTrack R ι f g allow inj read ok).index i ∈ A)
    (b : (linkTrack R ι f g allow inj read ok).index j ∈ A) : False := by
  let D := linkTrack R ι f g allow inj read ok
  have act := R.size read ok hv false (trackAt ι i)
  rcases act.1 (mt act.2 ne) with pos|neg
  · obtain ⟨si,fi⟩ := p.start read ok inj hv hi pos bi
    obtain ⟨sj,fj⟩ := p.start read ok inj hu hj (agree.symm.trans pos) bj
    exact D.start_apart src a b ij si sj (fi.trans (eq.trans fj.symm))
  obtain ⟨si,fi⟩ := p.finish read ok inj hv hi neg bi
  obtain ⟨sj,fj⟩ := p.finish read ok inj hu hj (agree.symm.trans neg) bj
  exact D.finish_apart dst a b ij si sj (fi.trans (eq.trans fj.symm))

end BookGates

end TriangleFree.Forest.Model
