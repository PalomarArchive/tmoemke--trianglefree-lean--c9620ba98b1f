-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldPlayable
public import TriangleFree.DarkJoint

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring Stage.Assembly.Copy
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b : Fin n} {own : Fin m → Fin n} {d : Fin m}
    {J : P.BookGates T own a b} {Z : J.panel.State}
    {r : H.Page → Fin m} {c : β}
    {Q : H.StepRule ι M (P.removed T)} {e : ↥(P.treeEdges T)}

theorem Reads.step (read : J.Reads (M ∘ ι) Z) (D : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 (M ∘ ι,c)) (px : P.pay (M ∘ ι,c) = P.opt 0)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (hm : G.Feasible M) (supply : P.Supplied T M ι Q)
    (works : ∀ (e : ↥(P.treeEdges T)) x z,
      G.Completed M (P.bookSites T (.inl e)) ∅ x z → G.Admissible M z →
      J.Playable ι R Q Z x e) :
    ∃ b : Books J.panel k, b.Part R (J.layout D l ev) ι Z (P.removed T) (fun _ => True) := by
  obtain ⟨r,old⟩ := D.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  let move := P.bookMove T a b ι R r
  refine ⟨J.routing ι R Z move,J.route_links ι R Z move D l ev same,?_,
    fun _ _ h => (h trivial).elim,read.span_stars R inj same D l ev hm rfl,?_⟩
  · intro z ok i j x y left right
    change G.Completed M (P.bookSites T i) ∅ x z at left
    change G.Completed M (P.bookSites T j) ∅ y z at right
    have assignments := reassign_reverse a b old.partners
      (D.chart_partners l ev hx px same inj left) (D.chart_partners l ev hx px same inj right)
      (D.chart_shared l ev hx px same inj ok left right)
    change P.bookMove T a b ι R r i j x = -P.bookMove T a b ι R r j i y
    exact (congrArg₂ (· + ·) assignments (transfer_joint a b R same ok left right)).trans (neg_add _ _).symm
  rintro (e|i) _
  · exact read.tree_gate D l ev hx px same inj hm old supply (works e)
  exact read.route_hub R move D l ev same hm bookMove_hub i

end TriangleFree.Forest.Model.BookGates
