-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightBlueTest
public import TriangleFree.JointBlue
public import TriangleFree.TrackReady

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b u v r : Fin n} {S T : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d h c : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {K : H.Page} {f g : Fin m → Fin (n+n)} {agree : TipTest n m}
    {Q : H.StepRule ι M (P.removed T)} {q : β}

/-- For a dry blue book, keep leaf-tip turns only. Equal signs at
one exposed position force each imported chord away from the tree-edge
insertion block. This holds simultaneously for every transfer. -/
theorem playable_blue
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i)) (hm : G.Feasible M)
    (read : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)
    (off : M (ι e.val) = false) (on : reported x (ι e.val) = true)
    (dry : P.Dry T (M ∘ ι) e.val) :
    J.Playable ι R Q Z x e := by
  have trace := J.traces_link same plan l ev read ok R Z inj hm
    (fun v _ _ => v ∉ T) (fun _ hv _ _ => hv)
  refine playable_blue_of_apart plan l ev inj same read off on dry trace ?_
  intro A src dst h K send
  exact (J.located read ok ι R Z).blue_separation inj same read ok l (A := A) src dst send

end TriangleFree.Forest.Model.BookGates
