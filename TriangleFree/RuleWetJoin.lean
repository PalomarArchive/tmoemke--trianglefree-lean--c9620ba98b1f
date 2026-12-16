-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleWet
public import TriangleFree.SpanRoom
public import TriangleFree.FoldPlayable

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Query TurnPath
open scoped Classical
variable {n m k : ℕ} {G : Graph n k} {H : Graph n m} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k} {ι : Fin m → Fin k}
    {x z : Transcript n k} {K : H.Page}
    {a b u v w : Fin n} {d i j : Fin m} {own : Fin m → Fin n}
    {e : ↥(P.treeEdges T)} (J : P.BookGates T own a b) (R : G.TurnRule M) (Z : J.panel.State)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z)
    (ok : G.Admissible M z) (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
include same plan l ev

/-- Two changes at an internal tip of the same color and opposite
signs belong to one trail even though no physical star pairs them. -/
theorem wet_join (F : Frame K w u v i e.val j) (hk : K ∈ P.T) (hj : j ∈ P.treeEdges T)
    (old : (M ∘ ι) i = (M ∘ ι) j) (new : (reported x ∘ ι) i = (reported x ∘ ι) j)
    (disagree : ¬ tipAgree ι R x u i j) (A : Finset (Fin m)) :
    let Y := blend (M ∘ ι) (reported x ∘ ι) (J.wetTrack ι R Z inj read ok).index A
    Y i = Y j := by
  by_cases ne : (M ∘ ι) i = (reported x ∘ ι) i
  · simp only [blend,← old,← new,ne,ite_self]
  have change : (M ∘ ι) j ≠ (reported x ∘ ι) j := by rwa [← old,← new]
  have seen := (center_link ι F.F.symm F.E.symm same ne).2
  have ah := at_link F.E
  have aj := at_link F.H.symm
  have left := (R.size read ok seen false (trackAt ι i)).1
    ((G.star_changed (read.coherence ok) read.legal (answer_mem (read.queried seen)) M (ι i)).mpr
      ⟨by rw [← same]; exact ah,ne⟩)
  have right := (R.size read ok seen false (trackAt ι j)).1
    ((G.star_changed (read.coherence ok) read.legal (answer_mem (read.queried seen)) M (ι j)).mpr
      ⟨by rw [← same]; exact aj,change⟩)
  have opp : R.signs x u false (trackAt ι j) = -R.signs x u false (trackAt ι i) := by
    change ¬ R.signs x u false (trackAt ι i) = R.signs x u false (trackAt ι j) at disagree
    omega
  have hu := (F.inside e.property hj).2.1
  have nh : ¬trackHub H e.val u := by
    have ux := F.H.ne.symm
    have uy := F.E.ne
    rcases F.F with h|h <;> simp [trackHub,h,ux,uy]
  have pass : Pass P T e.val ι R x u i j :=
    ⟨mem_envelope.mpr (.inr ⟨K,hk,F.swap.mem,F.mem⟩),
      mem_envelope.mpr (.inr ⟨K,hk,F.swap.mem,F.turn.mem⟩),ah,aj,
      F.E.apart F.H.symm F.F.ne.symm,fun h => (h.elim nh (fun out => out hu)).elim⟩
  have eq := J.location_page ι R Z x e plan l ev K hk F.swap.mem u i j F.mem F.turn.mem ah aj hu
  have tags := J.wet_pair R Z inj read ok seen pass left opp eq
  dsimp only
  rw [blend,blend,tags,old,new]

include hm in
theorem wet_tests (miss : (M ∘ ι) e.val = false) (off : (reported x ∘ ι) e.val = false)
    (wet : ¬P.Dry T (M ∘ ι) e.val) (Q : H.StepRule ι M (P.removed T))
    (A : Finset (Fin m)) :
    let Y := blend (M ∘ ι) (reported x ∘ ι) (J.wetTrack ι R Z inj read ok).index A
    P.HybridTest T (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x)
      (ChartTurn G (P.bookSites T (.inl e)) ∅ x Q) e.val Y ∧ P.Room T e.val Y := by
  obtain ⟨cap,room⟩ := (J.wet_held R Z inj same hm read ok).room inj same plan l ev hm
    e.property read ok A
  have dead : ¬ tint (M ∘ ι) (reported x ∘ ι) e.val = true := by rw [tint,miss,off]; decide
  dsimp only
  rw [HybridTest,ite_eq_right dead]
  refine ⟨⟨?_,fun _ => cap,fun bad => (wet bad).elim,?_⟩,room⟩
  · intro i
    unfold blend
    split <;> simp
  intro _ K w u v c f F hk hf old new disagree
  exact J.wet_join R Z inj same read ok plan l ev F hk hf old new disagree A

end TriangleFree.Forest.Model.BookGates
