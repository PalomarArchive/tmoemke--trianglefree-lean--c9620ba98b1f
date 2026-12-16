-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkAssign
public import TriangleFree.WireTreeRule

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f c : Fin m} {K : G.Page} {M N : Word m}
    {pay : G.Page → Fin m}

/-- Use the same fixed choice on a word or the survey in a chart.
Only the set of allowable partners and the fallback matter. -/
noncomputable def pickFree (A : Fin m → Prop) (fallback : Fin m) :=
  if h : ∃ e, A e then h.choose else fallback

noncomputable def wordChoice (P : Model G β) (T : Finset (Fin n)) (N : Word m)
    (K : G.Page) : Fin m :=
  pickFree (P.freeChoice T N K) (P.anchor T K)

theorem HubPlan.wordChoice_allocates (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hn : G.Feasible N) :
    P.Allocates T N (P.wordChoice T N) := by
  obtain ⟨pay,alloc⟩ := R.allocate l ev hn.1
    (fun K _ => ((G.feasible_iff_avoids _).mp hn).2 K (mem_univ _))
  intro K hk
  have good : ∃ e, P.freeChoice T N K e := ⟨pay K,alloc K hk⟩
  rw [wordChoice,pickFree,dite_eq_left good]
  exact good.choose_spec

theorem HubPlan.wordChoice_visible (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hm : G.Feasible M) (hn : G.Feasible N) :
    P.VisiblePay T M N (P.wordChoice T N) :=
  (R.wordChoice_allocates l ev hn).visible l hm.1

end TriangleFree.Forest.Model
