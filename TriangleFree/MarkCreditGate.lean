-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCreditPivots
public import TriangleFree.CompareTrails
public import TriangleFree.WireTreeReassign

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X M N : Word m} {x : Word m × β}
    {K : G.Page}
variable {E : Type} [DecidableEq E] {test : Word m → Prop}
    {r t : G.Page → Fin m} {amount H : ℚ}

theorem Offer.gate (offer : P.Offer T a b e x.1 N amount test)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (J : P.Gate T own a b e (projectAt G e))
    {B : Word (n+n)} (ref : P.Labels T e x.1 B)
    (src dst : E → Fin (n+n)) (I : Finset E) (tag : Fin m → E)
    (cover : ∀ i, x.1 i ≠ N i → tag i ∈ I)
    (hybrid : ∀ A ⊆ I, A.Nonempty → Set.InjOn src A → Set.InjOn dst A →
      let X := Wiring.blend x.1 N tag A
      test X ∧ P.Room T e X ∧ ∃ D, P.Labels T e X D ∧
        Trails.Realizes src dst A (ParitySites.project (projectAt G e) B)
          (ParitySites.project (projectAt G e) D)) :
    Trails.Pays src dst I J.S (ParitySites.project (projectAt G e) B) J.F
      (P.bookBase T own a b e N + amount - P.quoted T own a b e x.1) := by
  obtain ⟨cost,total,works⟩ := offer.additive l own tag I cover
  apply R.gate_trails l ev hx px he J ref src dst I cost total
  intro A sub ne sf sg
  obtain ⟨ok,room,D,lab,net⟩ := hybrid A sub ne sf sg
  exact ⟨_,D,room,lab,net,works A ok room⟩

/-- The gate credit includes all partner changes, even for an unchanged
chord whose charge moves. The scalar H is a separate net transfer, whose
cancellation is a cross-book obligation. -/
theorem Offer.gate_ledger
    (offer : P.Offer T a b e x.1 N
      ((∑ K ∈ P.charged T N t e, P.pagePrice a b K) + H) test)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (J : P.Gate T own a b e (projectAt G e))
    {B : Word (n+n)} (ref : P.Labels T e x.1 B)
    (old : P.Allocates T x.1 r) (new : P.Partners T N t)
    (src dst : E → Fin (n+n)) (I : Finset E) (tag : Fin m → E)
    (cover : ∀ i, x.1 i ≠ N i → tag i ∈ I)
    (hybrid : ∀ A ⊆ I, A.Nonempty → Set.InjOn src A → Set.InjOn dst A →
      let X := Wiring.blend x.1 N tag A
      test X ∧ P.Room T e X ∧ ∃ D, P.Labels T e X D ∧
        Trails.Realizes src dst A (ParitySites.project (projectAt G e) B)
          (ParitySites.project (projectAt G e) D)) :
    let i : P.BookIndex T := .inl ⟨e,he⟩
    Trails.Pays src dst I J.S (ParitySites.project (projectAt G e) B) J.F
      ((∑ j, P.removedCoeff T own a b i j * (bit (N j) - bit (x.1 j))) +
        (∑ u, P.reassign T a b x.1 N r t i u) + H) := by
  let i : P.BookIndex T := .inl ⟨e,he⟩
  have eq :
      (∑ j, P.removedCoeff T own a b i j * (bit (N j) - bit (x.1 j))) +
        (∑ u, P.reassign T a b x.1 N r t i u) + H =
       P.bookBase T own a b e N + ((∑ K ∈ P.charged T N t e, P.pagePrice a b K) + H) -
         P.quoted T own a b e x.1 := by
    rw [reassign_delta own a b l old.partners new,quoted,R.old_credit l ev hx px he old]
    simp only [reassigned,i,bookBase]
    ring
  dsimp only
  rw [eq]
  exact offer.gate R l ev hx px he J ref src dst I tag cover hybrid

end TriangleFree.Forest.Model
