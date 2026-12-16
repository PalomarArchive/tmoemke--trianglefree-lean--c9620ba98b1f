-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightTest

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

variable {agree : TipTest n m}

theorem HubPlan.no_blue (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (wet : ¬ (x.1 e = false ∧ N e = true ∧ P.Dry T x.1 e)) :
    P.imports (P.BlueSend T x.1 N agree) e = ∅ := by
  refine eq_empty_of_forall_notMem fun _ hk => ?_
  obtain ⟨_,_,send⟩ := mem_filter.mp hk
  exact wet ⟨send.2.2.2.2.2.1,send.2.2.2.2.2.2.1,R.blue_dry l ev hx px send⟩

/-- All live books, including both types of transfer receiver. The
test is independent of the laminar partition used to group changes. -/
theorem HubPlan.bright_payment (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (he : e ∈ P.treeEdges T) (hx : P.Valid 0 x)
    (px : P.pay x = P.opt 0) (hn : G.Feasible N) (live : tint x.1 N e = true)
    (small : (P.litPages x.1 N e).card ≤ 2)
    (turns : P.BookTurns T x.1 N (P.wordChoice T N) J) :
    P.Offer T a b e x.1 N
      ((∑ K ∈ P.charged T N (P.darkChoice T x.1 N) e, P.pagePrice a b K) +
       (∑ K ∈ P.imports (P.RedSend T x.1 N agree) e, P.pagePrice a b K) +
       (∑ K ∈ P.imports (P.BlueSend T x.1 N agree) e, P.pagePrice a b K))
      (P.BrightTest T x.1 N agree J e) := by
  have vis := darkChoice_pay ((R.wordChoice_allocates l ev hn).visible l (optimal_cap hx))
  have lit := R.dark_lit l ev hx px live
  by_cases dry : x.1 e = false ∧ N e = true ∧ P.Dry T x.1 e
  · have no : P.imports (P.RedSend T x.1 N agree) e = ∅ := by
      refine eq_empty_of_forall_notMem fun _ hk => ?_
      obtain ⟨_,_,send⟩ := mem_filter.mp hk
      exact Bool.false_ne_true (dry.1.symm.trans send.2.2.2.2.2.1)
    rw [lit.none l vis dry.2.1,no,sum_empty,zero_add,zero_add]
    exact R.offer_dry_receiver l ev hx px he hn dry.1 dry.2.1 dry.2.2
  rw [R.no_blue l ev hx px dry,sum_empty,add_zero]
  rcases (P.imports (P.RedSend T x.1 N agree) e).eq_empty_or_nonempty with nil|⟨K,hk⟩
  · rw [nil,sum_empty,add_zero]
    exact (R.bright_choice l ev hx px he hn live small turns).restrict
      (fun X h => ⟨h.ordinary nil dry,h.cap (fun ⟨off,d⟩ => dry ⟨off,
        (Bool.or_eq_true_iff.mp live).resolve_left (Bool.eq_false_iff.mp off),d⟩)⟩)
  obtain ⟨_,f,send⟩ := mem_filter.mp hk
  exact R.offer_red_receiver l ev hx px hn.1 lit vis send

end TriangleFree.Forest.Model
