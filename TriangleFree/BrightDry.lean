-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightOffer
public import TriangleFree.DarkSquare

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

/-- In a dry book all selected leaf spokes of any hybrid come from
the new word. The old auxiliary partners may have either color. -/
theorem Dry.fan_sub (dry : P.Dry T M e) (h : ∀ i, X i = true → tint M N i = true)
    (link : G.Links e u v) : P.fan T X e u ⊆ P.fan T N e u := by
  intro K hk
  obtain ⟨mem,w,out,p,f,g,H,on⟩ := mem_fan.mp hk
  refine mem_fan.mpr ⟨mem,w,out,p,f,g,H,?_⟩
  apply (Bool.or_eq_true_iff.mp (h g on)).resolve_left
  intro old
  have bad : K ∈ P.fan T M e u := H.fan_iff.mpr ⟨mem,out,old⟩
  rw [dry.2 _ _ link] at bad
  exact notMem_empty _ bad

theorem Dry.no_full (dry : P.Dry T M e)
    (he : e ∈ P.treeEdges T) (avoid : P.AvoidBundle T N) (on : N e = true)
    (h : ∀ i, X i = true → tint M N i = true) :
    P.fullTips T e X = ∅ := by
  have sub := inter_subset_inter (dry.fan_sub h (G.links_edge e))
    (dry.fan_sub h (G.links_edge e).symm)
  rw [avoid.no_full (G.links_edge e) he on] at sub
  exact Subset.antisymm sub (empty_subset _)

theorem Dry.no_overload (dry : P.Dry T M e)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (cap : ∀ i, G.degree N i ≤ 2) (on : N e = true)
    (h : ∀ i, X i = true → tint M N i = true) : ¬ P.Overloaded T e X := by
  intro bad
  apply bad.2
  intro u v link
  have le := R.fan_cap l ev cap he link
  rw [on,Bool.toNat_true] at le
  exact (card_le_card (dry.fan_sub h link)).trans (by omega)

theorem routed_on (l : P.Laws) (hk : K ∈ P.routed T N e)
    (on : X (P.chordOf T K) = true) : K ∈ P.routed T X e := by
  obtain ⟨ch,ek⟩ := mem_routed.mp hk
  exact mem_routed.mpr ⟨(P.chords_mask l T X K).mpr ⟨((P.chords_mask l T N K).mp ch).1,on⟩,ek⟩

/-- At a dry blue receiver every subset of routed charges can be
transferred. A tested block containing the blue edge cannot insert
a transferred chord. Otherwise all selected chords pay separately. -/
theorem HubPlan.offer_blue_receiver (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (hn : G.Feasible N) (_off : x.1 e = false) (on : N e = true)
    (dry : P.Dry T x.1 e) {U : Finset G.Page} (sub : U ⊆ P.routed T N e)
    {test : Word m → Prop} (hybrid : ∀ X, test X → ∀ i, X i = true → tint x.1 N i = true)
    (sep : ∀ X, test X → X e = true → ∀ K ∈ U, X (P.chordOf T K) = false) :
    P.Offer T a b e x.1 N (∑ K ∈ U, P.pagePrice a b K) test := by
  refine ⟨0,P.pivotTax a b U (P.chordOf T),pivotTax_linear,?_,?_,?_⟩
  · rw [R.credit_inactive l ev he hx px (.inr dry.1),zero_add]
    symm
    apply P.pivotTax_zero
    intro K hk
    refine Bool.eq_false_iff.mpr fun sel => ?_
    have bad := routed_on l (sub hk) sel
    rw [dry.1] at bad
    exact notMem_empty _ bad
  · rw [zero_add,P.pivotTax_all a b (fun _ hk => (P.chordOf_spec l (mem_routed.mp (sub hk)).1).2)]
  intro X h room
  rw [zero_add]
  cases select : X e with
  | true =>
    have avoid : P.AvoidBundle T N :=
      fun K _ => ((G.feasible_iff_avoids _).mp hn).2 K (mem_univ _)
    rw [P.pivotTax_zero a b (sep X h select)]
    exact R.credit_nonneg l ev he (fun _ => .inr (dry.no_full he avoid on (hybrid X h)))
  | false =>
    apply le_trans _ (R.credit_routed l ev he select room
      (dry.no_overload R l ev he hn.1 on (hybrid X h)))
    have inside : U.filter (fun K => X (P.chordOf T K) = true) ⊆ P.routed T X e := by
      intro K hk
      obtain ⟨inU,sel⟩ := mem_filter.mp hk
      exact routed_on l (sub inU) sel
    have le := sum_le_sum_of_subset_of_nonneg (f := P.pagePrice a b) inside (by
      intro K hk _
      obtain ⟨mem,ek⟩ := routed_at hk
      exact (R.prices l ev he mem ek).2.1.le)
    rw [sum_filter] at le
    simpa only [pivotTax,bit,mul_ite,mul_one,mul_zero] using le

end TriangleFree.Forest.Model
