-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackOutside

@[expose] public section

/-! Every completed book chart admits a local receipt as soon as the
individual terminal incidences are traced, and the pricing and room
checks hold on the tested subcollections. -/
namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T U V : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {D : BookTrack n m}

namespace Traces
variable (trace : J.Traces ι R Z x e D) (inj : Function.Injective ι)
    (same : ∀ i, H.edge i = G.edge (ι i)) (plan : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (read : J.Reads (M ∘ ι) Z) (hm : G.Feasible M)
    (c : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)

include trace inj same plan l ev read hm c ok

theorem receipt {r t : H.Page → Fin m} {q : β} {h : ℚ} {test : Word m → Prop}
    (valid : P.Valid 0 (M ∘ ι,q)) (optimal : P.pay (M ∘ ι,q) = P.opt 0)
    (old : P.Allocates T (M ∘ ι) r) (new : P.Partners T (reported x ∘ ι) t)
    (offer : P.Offer T a b e.val (M ∘ ι) (reported x ∘ ι)
      ((∑ K ∈ P.charged T (reported x ∘ ι) t e.val, P.pagePrice a b K) + h) test)
    (check : ∀ A ⊆ D.labels, A.Nonempty → Set.InjOn D.src A → Set.InjOn D.dst A →
      let X := blend (M ∘ ι) (reported x ∘ ι) D.index A
      test X ∧ P.Room T e.val X) :
    Stage.BookPath.Receipt (J.panel.cell (.inl e)) (J.row Z e) (J.treeSignal ι R Z x e)
      ((∑ j, P.removedCoeff T own a b (.inl e) j * (bit (reported x (ι j)) - bit (M (ι j)))) +
       (∑ u, P.reassign T a b (M ∘ ι) (reported x ∘ ι) r t (.inl e) u) + h) := by
  obtain ⟨B,ref,eq⟩ := read.labels e
  refine ⟨m,D.labels,D.src,D.dst,trace.signal inj same plan l ev read hm c ok,?_⟩
  rw [eq]
  refine offer.gate_ledger plan l ev valid optimal e.property (J.gate e) ref old new
    D.src D.dst D.labels D.index (fun i _ => mem_image_of_mem _ (mem_univ i)) ?_
  intro A sub ne fx gy
  obtain ⟨tested,room⟩ := check A sub ne fx gy
  exact ⟨tested,room,D.realizes l ref (trace.hubs same l c ok)
    (trace.outside inj same plan l ev read hm c ok ref eq) A⟩

end Traces
end TriangleFree.Forest.Model.BookGates
