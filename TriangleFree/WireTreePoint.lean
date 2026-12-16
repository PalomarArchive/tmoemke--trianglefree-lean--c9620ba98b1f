-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeRule

@[expose] public section

/-! A pointwise estimate for the entire terminal change of a book.
There is one allocation rule for all answers, and the transfers of
the original edge coefficients cancel between two actual charts. -/
namespace TriangleFree.Graph
open Finset
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k}
    {X : Word k} {edge : Fin m → Fin k}

theorem Feasible.renumber (hx : G.Feasible X) (same : ∀ i, H.edge i = G.edge (edge i)) :
    H.Feasible (X ∘ edge) := by
  have inj : Function.Injective edge :=
    fun i j he => H.simple (by rw [same,same,he])
  constructor
  · intro v
    apply le_trans _ (hx.1 v)
    have eq : H.degree (X ∘ edge) v =
        ∑ i ∈ univ.image edge, G.incidence v i * bit (X i) := by
      rw [sum_image inj.injOn]
      simp only [degree,value,incidence,same,Function.comp_apply]
    rw [eq,degree,value]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    cases X i <;> simp [bit,incidence]
    split <;> simp
  intro i j o h
  have tri : G.Triangle (edge i) (edge j) (edge o) := by
    simpa only [Triangle,same] using h
  exact hx.2 _ _ _ tri

end TriangleFree.Graph

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {edge : Fin m → Fin k} {c : β}
    {a b : Fin n} {own : Fin m → Fin n} {d : Fin m}
    {J : P.BookGates T own a b} {A : J.panel.State} {r : H.Page → Fin m}

theorem HubPlan.chart_allocates (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (same : ∀ i, H.edge i = G.edge (edge i)) (hx : G.Completed M U V x z) :
    P.Allocates T (reported x ∘ edge) (P.thinChoice T G edge M x) := by
  have ok := hx.feasible.renumber same
  exact R.thinChoice_allocates l ev same M hx.legal ok.1
    (fun K _ => ((H.feasible_iff_avoids _).mp ok).2 K (mem_univ _))

theorem chart_reverse (a b : Fin n) (l : P.Laws)
    (same : ∀ i, H.edge i = G.edge (edge i)) (hr : P.Allocates T (M ∘ edge) r)
    (ok : G.Admissible M z) {v u : P.BookIndex T}
    (left : G.Completed M (P.bookSites T v) V x z)
    (right : G.Completed M (P.bookSites T u) W y z) :
    P.reassign T a b (M ∘ edge) (reported x ∘ edge) r (P.thinChoice T G edge M x) v u =
      -P.reassign T a b (M ∘ edge) (reported y ∘ edge) r (P.thinChoice T G edge M y) u v :=
  reassign_joint a b l same hr.partners ok (P.thinRule T edge) left right

theorem BookGates.Reads.chart_gain (read : J.Reads (M ∘ edge) A) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (hm : P.Valid 0 (M ∘ edge,c))
    (pm : P.pay (M ∘ edge,c) = P.opt 0) (hr : P.Allocates T (M ∘ edge) r)
    (same : ∀ i, H.edge i = G.edge (edge i)) (hx : G.Completed M U V x z)
    (e : ↥(P.treeEdges T)) {B : Word (n+n)} (labels : P.Labels T e.val (reported x ∘ edge) B) :
    ParitySites.project (projectAt H e.val) B ∈ (J.gate e).S ∧
    (∑ j, P.removedCoeff T own a b (.inl e) j * (bit (reported x (edge j)) - bit (M (edge j)))) +
      (∑ u, P.reassign T a b (M ∘ edge) (reported x ∘ edge) r (P.thinChoice T G edge M x)
        (.inl e) u) ≤
      (J.gate e).F (ParitySites.project (projectAt H e.val) B) - (J.gate e).F (J.row A e) := by
  have ok := hx.feasible.renumber same
  exact read.reassign_gain R l ev hm pm hr ok.1
    (fun K _ => ((H.feasible_iff_avoids _).mp ok).2 K (mem_univ _))
    (R.chart_allocates l ev same hx) e labels

end TriangleFree.Forest.Model
