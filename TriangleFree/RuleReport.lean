-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleChart

@[expose] public section

namespace TriangleFree.Forest.Model.Supplied
open Graph Finset Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x z : Transcript n k} {ι : Fin m → Fin k} {K : H.Page}
    {U V : Finset (Fin n)} {W : TurnKey n k} {e : Fin m}
    {A : H.StepRule ι M (P.removed T)} (supply : P.Supplied T M ι A) (l : P.Laws)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (read : G.Completed M U V x z) (ok : G.Admissible M z)
include supply l inj same read ok

theorem leaf (he : e ∈ P.treeEdges T)
    (free : ¬ P.Busy T (M ∘ ι) (reported x ∘ ι) (P.wordChoice T (reported x ∘ ι)) e)
    (leaf : P.Leaf T (M ∘ ι) (reported x ∘ ι) e K) :
    ∃ v i j, ChartTurn G U V x A v i j ∧ i ∈ K.val ∧ j ∈ K.val := by
  obtain ⟨_,_,_,_,_,_,F⟩ := leaf.2.2
  have heK := F.mem
  by_cases seen : ∃ W, ReadKey G M U V x W ∧ ι e ∈ W.1
  · obtain ⟨W,key,hit⟩ := seen
    have sub := key.actual same leaf.2.1 heK hit
    have idle : ¬ P.Busy T (M ∘ ι) (reported W.2 ∘ ι)
        (P.wordChoice T (reported W.2 ∘ ι)) e := by
      rintro ⟨L,need⟩
      have inside := key.actual same (key.pull need.1.2) need.2.2.1 hit
      exact free ⟨L,need.change l (fun i hi => key.eq read (inside i hi))
        (key.pay same read ok P T inside)⟩
    obtain ⟨J,turn,act⟩ := supply.local_turns inj same read key
    obtain ⟨v,i,j,h,hi,hj⟩ := turn.leaf he idle K
      ⟨leaf.1,key.localWord read sub,leaf.2.2⟩
    exact ⟨v,i,j,act v i j h (sub i hi) (sub j hj),hi,hj⟩
  obtain ⟨J,turn,_⟩ := supply (univ,x) (feasible_pull inj same read.feasible)
  obtain ⟨v,i,j,h,hi,hj⟩ := turn.leaf he free K leaf
  exact ⟨v,i,j,⟨turn.opp _ _ _ h,fun W key pos =>
    (seen ⟨W,key,key.actual same leaf.2.1 hi pos e heK⟩).elim⟩,hi,hj⟩

theorem hook
    (want : P.Wants T (M ∘ ι) (reported x ∘ ι) (P.wordChoice T (reported x ∘ ι)) e K) :
    ∃ L, P.Wants T (M ∘ ι) (reported x ∘ ι) (P.wordChoice T (reported x ∘ ι)) e L ∧
      ∃ v, ChartTurn G U V x A v e (P.chordOf T L) := by
  by_cases seen : ∃ W, ReadKey G M U V x W ∧ ι e ∈ W.1
  · obtain ⟨W,key,hit⟩ := seen
    have sub := key.actual same want.1.1.2 want.1.2.2.1 hit
    obtain ⟨J,turn,act⟩ := supply.local_turns inj same read key
    obtain ⟨L,hL,v,p⟩ := turn.hook (want.change l
      (fun i hi => (key.eq read (sub i hi)).symm) (key.pay same read ok P T sub).symm)
    have inside := key.actual same (key.pull hL.1.1.2) hL.1.2.2.1 hit
    exact ⟨L,hL.change l (fun i hi => key.eq read (inside i hi)) (key.pay same read ok P T inside),
      v,act v _ _ p hit (inside _ (hL.1.1.ch l).mem)⟩
  obtain ⟨v,_⟩ := TurnRule.page_meet want.1.2.2.1 (want.1.1.ch l).mem
  exact ⟨K,want,v,want.opp,fun W key hit => (seen ⟨W,key,hit⟩).elim⟩

theorem center {w u v : Fin n} {c f : Fin m}
    (F : Frame K w u v c e f) (hf : f ∈ P.treeEdges T)
    (need : P.Needs T (M ∘ ι) (reported x ∘ ι) (P.wordChoice T (reported x ∘ ι)) e K)
    (mark : 2 ≤ (P.fan T (tint (M ∘ ι) (reported x ∘ ι)) e w).card)
    (op : Opposite (M ∘ ι) (reported x ∘ ι) e f) : ChartTurn G U V x A w e f := by
  refine ⟨op,?_⟩
  intro W key hit
  have sub := key.actual same need.1.2 need.2.2.1 hit
  have other := sub _ F.turn.mem
  have hw : w ∈ K.sites := (at_link F.F).elim
    (fun h => h ▸ (K.sites_of_mem F.swap.mem).1) (fun h => h ▸ (K.sites_of_mem F.swap.mem).2)
  rw [← key.fan same read ok P T sub e hw] at mark
  obtain ⟨J,turn,act⟩ := supply.local_turns inj same read key
  have forced := turn.center F hf (need.change l
    (fun i hi => (key.eq read (sub i hi)).symm) (key.pay same read ok P T sub).symm)
    mark ((key.opp read hit other).mpr op)
  exact (act w e f forced hit other).2 W key hit

/-- All book turns computed on component keys work on the completed
reader's word, with the very same thin assignment as on the chart.
This applies even when the common record has no global completion. -/
theorem report :
    P.BookTurns T (M ∘ ι) (reported x ∘ ι) (P.thinChoice T G ι M x) (ChartTurn G U V x A) := by
  rw [← P.wordChoice_chart T same M read.legal]
  exact ⟨fun _ _ _ h => h.1,fun he free _ h => supply.leaf l inj same read ok he free h,
    fun h => supply.hook l inj same read ok h,
    fun F hf h => supply.center l inj same read ok F hf h⟩

end TriangleFree.Forest.Model.Supplied
