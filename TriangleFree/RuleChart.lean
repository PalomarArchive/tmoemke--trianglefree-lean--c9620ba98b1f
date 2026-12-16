-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleView
public import TriangleFree.RuleCongr

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x z : Transcript n k} {ι : Fin m → Fin k} {K : H.Page}
    {u v : Fin n} {U V : Finset (Fin n)} {W W' : TurnKey n k} {e i j : Fin m}
    {D : Finset (Fin m)} {Q : H.StepRule ι M D}

/-- When using the charge argument at one gate, only pages seen from
its centers need physical turns. At all such pages this relation
requires the actual pair on the indicated component key. -/
def ChartTurn (G : Graph n k) (U V : Finset (Fin n)) (x : Transcript n k)
    (Q : H.StepRule ι M D) (v : Fin n) (i j : Fin m) : Prop :=
  Opposite (M ∘ ι) (reported x ∘ ι) i j ∧
  ∀ W, ReadKey G M U V x W → ι i ∈ W.1 → Q.pair W v i j

theorem ChartTurn.of_pair (hW : ReadKey G M U V x W) (read : G.Completed M U V x z)
    (p : Q.pair W v i j) : ChartTurn G U V x Q v i j := by
  obtain ⟨hi,_,ne,a⟩ := Q.valid _ _ _ _ p
  obtain ⟨hj,_,_,b⟩ := Q.valid _ _ _ _ ((Q.pairs W v).swap p)
  refine ⟨(hW.opp read hi hj).mp ⟨ne,a,b.symm⟩,?_⟩
  intro W' hW' hi'
  exact hW.unique hW' hi hi' ▸ p

theorem ChartTurn.request (p : ChartTurn G U V x Q v i j)
    (same : ∀ i, H.edge i = G.edge (ι i)) (hv : u ∈ G.centers M (reported x) U V)
    (hit : AtSite H e u) (he : e ∈ K.val) (hi : i ∈ K.val)
    (vis : ∀ i ∈ K.val, tint (M ∘ ι) (reported x ∘ ι) i = true) :
    ∃ W ∈ G.views M x u, Q.pair W v i j := by
  obtain ⟨W,sub,seen⟩ := G.mark_view_seed same K vis
  have hw : W ∈ G.views M x u := hit.elim (fun h => h ▸ (seen e he).1)
    (fun h => h ▸ (seen e he).2)
  exact ⟨W,hw,p.2 W ⟨u,hv,hw⟩ (sub i hi)⟩

namespace Supplied
variable {A : H.StepRule ι M (P.removed T)} (supply : P.Supplied T M ι A)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (read : G.Completed M U V x z) (ok : G.Admissible M z) (hW : ReadKey G M U V x W)
include supply inj same read hW

theorem local_turns :
    ∃ J, P.BookTurns T (M ∘ ι) (reported W.2 ∘ ι)
        (P.wordChoice T (reported W.2 ∘ ι)) J ∧
      ∀ v i j, J v i j → ι i ∈ W.1 → ι j ∈ W.1 → ChartTurn G U V x A v i j := by
  obtain ⟨u,hu,hw⟩ := hW
  obtain ⟨J,turn,act⟩ := supply W (feasible_pull inj same (G.view_feasible read.feasible hw))
  exact ⟨J,turn,fun v i j jv hi hj =>
    ChartTurn.of_pair ⟨u,hu,hw⟩ read (act v i j jv hi hj)⟩

end Supplied
end TriangleFree.Forest.Model
