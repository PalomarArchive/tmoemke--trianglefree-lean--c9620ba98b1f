-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireReportBase
public import TriangleFree.WireReportHub

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T : Finset (Fin n)} {M : Word k}
    {edge : Fin m → Fin k} {c : β}
    {a b : Fin n} {own : Fin m → Fin n} {d : Fin m}
    {J : P.BookGates T own a b} {A : J.panel.State} {r : H.Page → Fin m}

noncomputable def bookTransfer (J : P.BookGates T own a b) (G : Graph n k)
    (M : Word k) (edge : Fin m → Fin k) (r : H.Page → Fin m)
    (i j : J.panel.I) (x : Transcript n k) : ℚ :=
  P.reassign T a b (M ∘ edge) (reported x ∘ edge) r (P.thinChoice T G edge M x) i j

theorem Reads.report (read : J.Reads (M ∘ edge) A) (R : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (hm : P.Valid 0 (M ∘ edge,c))
    (pm : P.pay (M ∘ edge,c) = P.opt 0) (hr : P.Allocates T (M ∘ edge) r)
    (same : ∀ i, H.edge i = G.edge (edge i)) :
    (J.layout R l ev).Bills A G M edge (J.bookTransfer G M edge r)
      (fun X v => (P.occupied T X v : ℚ)) := by
  constructor
  · intro i j x
    have ht : P.Partners T (reported x ∘ edge) (P.thinChoice T G edge M x) :=
      P.pageChoice_partners T G M (P.thinRule T edge) x edge
    apply reassign_reverse a b hr.partners ht ht
    rcases i with e|v <;> rcases j with f|u
    · exact fun _ _ _ => ⟨Iff.rfl,fun _ => ⟨rfl,rfl⟩⟩
    all_goals trivial
  · intro z ok i j x left
    have common : P.SharedCharges T (reported x ∘ edge) (reported z ∘ edge)
        (P.thinChoice T G edge M x) (P.thinChoice T G edge M z) i j := by
      rcases i with e|v <;> rcases j with f|u
      · intro K he _
        obtain ⟨sel,pay⟩ := joint_choice l same ok (P.thinRule T edge) left he
        exact ⟨sel,fun h => ⟨rfl,pay h⟩⟩
      all_goals trivial
    have ht (w : Transcript n k) : P.Partners T (reported w ∘ edge) (P.thinChoice T G edge M w) :=
      P.pageChoice_partners T G M (P.thinRule T edge) w edge
    have self : P.SharedCharges T (reported z ∘ edge) (reported z ∘ edge)
        (P.thinChoice T G edge M z) (P.thinChoice T G edge M z) i j := by
      rcases i with e|v <;> rcases j with f|u
      · exact fun _ _ _ => ⟨Iff.rfl,fun _ => ⟨rfl,rfl⟩⟩
      all_goals trivial
    exact (reassign_reverse a b hr.partners (ht x) (ht z) common).trans
      (reassign_reverse a b hr.partners (ht z) (ht z) self).symm
  intro x ok hx
  have good := hx.renumber same
  have avoid : P.AvoidBundle T (reported x ∘ edge) :=
    fun K _ => ((H.feasible_iff_avoids _).mp good).2 K (mem_univ _)
  have ht := R.thinChoice_allocates l ev same M ok good.1 avoid
  obtain ⟨Y,hy⟩ := J.read R l ev good.1 avoid
  refine ⟨Y,hy.valid,hy.load,?_⟩
  rintro (e|i)
  · obtain ⟨B,hb,eq⟩ := hy.labels e
    have pay := (read.reassign_gain R l ev hm pm hr good.1 avoid ht e hb).2
    rw [← eq] at pay
    exact pay
  have pay := reassign_delta own a b l hr.partners ht.partners (.inr i)
  rw [hy.hub_value,read.hub_value]
  exact pay.le

end TriangleFree.Forest.Model.BookGates
