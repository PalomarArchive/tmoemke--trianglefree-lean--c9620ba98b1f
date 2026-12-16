-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FoldExact
public import TriangleFree.DarkTransfer
public import TriangleFree.TrackPay
public import TriangleFree.JointGate
public import TriangleFree.SpanStars

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Stage.Assembly.Copy
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b : Fin n} {own : Fin m → Fin n} {d : Fin m}
    {J : P.BookGates T own a b} {Z : J.panel.State}
    {r : H.Page → Fin m} {c : β}

noncomputable def bookMove (P : Model H β) (T : Finset (Fin n)) (a b : Fin n)
    (ι : Fin m → Fin k) (R : G.TurnRule M) (r : H.Page → Fin m)
    (i j : P.BookIndex T) (x : Transcript n k) : ℚ :=
  P.reassign T a b (M ∘ ι) (reported x ∘ ι) r (P.darkChoice T (M ∘ ι) (reported x ∘ ι)) i j +
    P.transfer T a b (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) i j

theorem bookMove_hub (i : ↥T) (j : P.BookIndex T) :
    P.bookMove T a b ι R r (.inr i) j = 0 := by
  funext x
  simp only [bookMove,reassign,rerouteCharge,transfer,freight,sub_self,add_zero,Pi.zero_apply]

variable (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 (M ∘ ι,c)) (px : P.pay (M ∘ ι,c) = P.opt 0)
    (same : ∀ i, H.edge i = G.edge (ι i)) (inj : Function.Injective ι)
    (hm : G.Feasible M)
include D l ev hx px same inj

theorem HubPlan.chart_partners {U V : Finset (Fin n)} (left : G.Completed M U V x z) :
    P.Partners T (reported x ∘ ι) (P.darkChoice T (M ∘ ι) (reported x ∘ ι)) :=
  D.dark_partners l ev hx px (D.wordChoice_allocates l ev (feasible_pull inj same left.feasible))

theorem HubPlan.chart_shared (ok : G.Admissible M z) {i j : P.BookIndex T}
    (left : G.Completed M (P.bookSites T i) ∅ x z) (right : G.Completed M (P.bookSites T j) ∅ y z) :
    P.SharedCharges T (reported x ∘ ι) (reported y ∘ ι) (P.darkChoice T (M ∘ ι) (reported x ∘ ι))
      (P.darkChoice T (M ∘ ι) (reported y ∘ ι)) i j := by
  rcases i with e|v <;> rcases j with f|u
  · intro K he hf
    obtain ⟨sel,pick⟩ := shared_choice l same ok (P.darkRule T (M ∘ ι) ι) left right K he hf
    refine ⟨sel,fun hit => ⟨rfl,?_⟩⟩
    have cx := feasible_pull inj same left.feasible
    have cy := feasible_pull inj same right.feasible
    have ex := D.dark_rule_at l ev hx px (B := M) same left.legal cx.1
      (fun K _ => ((H.feasible_iff_avoids _).mp cx).2 K (mem_univ _)) hit
    have ey := D.dark_rule_at l ev hx px (B := M) same right.legal cy.1
      (fun K _ => ((H.feasible_iff_avoids _).mp cy).2 K (mem_univ _)) (sel.mp hit)
    exact ex.symm.trans ((pick hit).2.trans ey)
  all_goals trivial

include hm in
theorem BookGates.Reads.chart_receipt (read : J.Reads (M ∘ ι) Z) (old : P.Allocates T (M ∘ ι) r)
    {e : ↥(P.treeEdges T)} (left : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)
    {B : BookTrack n m} (trace : J.Traces ι R Z x e B)
    {test : Word m → Prop}
    (offer : P.Offer T a b e.val (M ∘ ι) (reported x ∘ ι)
      ((∑ K ∈ P.charged T (reported x ∘ ι) (P.darkChoice T (M ∘ ι) (reported x ∘ ι)) e.val,
          P.pagePrice a b K) +
        ∑ j, P.transfer T a b (M ∘ ι) (reported x ∘ ι) (tipAgree ι R x) (.inl e) j) test)
    (check : ∀ A ⊆ B.labels, A.Nonempty → Set.InjOn B.src A → Set.InjOn B.dst A →
      let X := blend (M ∘ ι) (reported x ∘ ι) B.index A
      test X ∧ P.Room T e.val X) :
    Stage.BookPath.Receipt (J.panel.cell (.inl e)) (J.row Z e) (J.treeSignal ι R Z x e)
      ((J.routing ι R Z (P.bookMove T a b ι R r)).fee M (J.layout D l ev) ι (.inl e) x) := by
  have h := trace.receipt inj same D l ev read hm left ok hx px old
    (D.chart_partners l ev hx px same inj left) offer check
  change Stage.BookPath.Receipt _ _ _ ((∑ j, P.removedCoeff T own a b (.inl e) j *
    (bit (reported x (ι j)) - bit (M (ι j)))) + ∑ u, P.bookMove T a b ι R r (.inl e) u x)
  simp only [bookMove,sum_add_distrib,← add_assoc]
  exact h

end TriangleFree.Forest.Model
