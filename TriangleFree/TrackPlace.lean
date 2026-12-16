-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleMap
public import TriangleFree.TrackPay

@[expose] public section

/-! For a centered page its private tip routes to the terminal at the
common endpoint of the two tree edges. The partner thus has both
ends at a single hub. Each chord joins the two hub terminals. -/
namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T U V : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {D : BookTrack n m}

variable (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n k) (e : ↥(P.treeEdges T))

noncomputable def location (v : Fin n) (j : Fin m) : Fin (n+n) :=
  if v ∈ T then
    firstPort (if trackHub H e.val v then v else
      if (AtSite H j (H.edge e.val).1 ↔ j ∈ P.treeEdges T) then (H.edge e.val).1
      else (H.edge e.val).2)
  else trackPort v (trackSlot (G.slots (G.double M) false v) (starSlots (answer x v) false)
    (R.turns x v false) (J.tipGroup ι e) (J.tipBits Z e v) (trackAt ι j))

theorem location_hub (hv : trackHub H e.val v) (j : Fin m) :
    J.location ι R Z x e v j = firstPort v := by
  obtain ⟨_,u,w⟩ := mem_treeEdges.mp e.property
  have inside : v ∈ T := by rcases hv with rfl|rfl <;> assumption
  rw [location,ite_eq_left inside,ite_eq_left hv]

theorem location_out (hv : v ∉ T) (j : Fin m) :
    J.location ι R Z x e v j =
      trackPort v (trackSlot (G.slots (G.double M) false v) (starSlots (answer x v) false)
        (R.turns x v false) (J.tipGroup ι e) (J.tipBits Z e v) (trackAt ι j)) :=
  ite_eq_right hv

end TriangleFree.Forest.Model.BookGates
