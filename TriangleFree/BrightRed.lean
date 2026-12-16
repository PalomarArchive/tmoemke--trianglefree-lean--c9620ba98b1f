-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightLeaves

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

/-- The assigned charges on a live edge are visible. A new invisible
chord has to be sent to a different partner. -/
def LitCharges (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (pay : G.Page → Fin m) (e : Fin m) : Prop :=
  ∀ K ∈ P.charged T N pay e, P.Sight T M N K

theorem LitCharges.info (lit : P.LitCharges T M N pay e) (l : P.Laws)
    (vis : P.VisiblePay T M N pay) (hk : K ∈ P.charged T N pay e) :
    K ∈ P.litPages M N e ∧ N e = false := by
  have s := lit K hk
  obtain ⟨sel,rfl⟩ := mem_charged.mp hk
  obtain ⟨_,mem,off⟩ := vis.valid K s (P.chordOf_spec l sel).2
  exact ⟨mem_litPages.mpr ⟨s.page,mem,s.2⟩,off⟩

theorem LitCharges.none (lit : P.LitCharges T M N pay e) (l : P.Laws)
    (vis : P.VisiblePay T M N pay) (on : N e = true) :
    P.charged T N pay e = ∅ := by
  refine eq_empty_of_forall_notMem fun K hk => ?_
  exact Bool.noConfusion (on.symm.trans (lit.info l vis hk).2)

theorem LitCharges.idle (lit : P.LitCharges T M N pay e) (l : P.Laws)
    (vis : P.VisiblePay T M N pay) (he : e ∈ P.treeEdges T)
    (live : tint M N e = true) (idle : ¬ P.Busy T M N pay e) :
    P.charged T N pay e = ∅ := by
  refine eq_empty_of_forall_notMem fun K hk => ?_
  obtain ⟨page,off⟩ := lit.info l vis hk
  have sel := (Bool.or_eq_true_iff.mp live).resolve_right (Bool.eq_false_iff.mp off)
  obtain ⟨ch,eq⟩ := mem_charged.mp hk
  exact idle ⟨K,lit K hk,he,(mem_litPages.mp page).2.1,
    .inl ⟨sel,off,(P.chordOf_spec l ch).2,eq⟩⟩

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

theorem HubPlan.bright_cap {U : Finset G.Page} (pages : ∀ K ∈ U, K ∈ P.T ∧ e ∈ K.val)
    (small : U.card ≤ 2) :
    (∑ K ∈ U, P.pagePrice a b K) ≤ P.budget a b e := by
  have bound := R.page_sum l ev he U pages
  rcases U.eq_empty_or_nonempty with nil|pos
  · rw [nil,sum_empty]
    exact (R.budget_pos l he).le
  have num := card_pos.mpr pos
  simpa only [show (U.card + 1) / 2 = 1 by omega,Nat.cast_one,one_mul] using bound

theorem HubPlan.bright_red_cap (live : tint M N e = true)
    (lit : P.LitCharges T M N pay e) (vis : P.VisiblePay T M N pay)
    (small : (P.litPages M N e).card ≤ 2) :
    (∑ K ∈ P.charged T N pay e, P.pagePrice a b K) +
      (∑ K ∈ P.fullTips T e (tint M N), P.pagePrice a b K) ≤ P.budget a b e := by
  have sub : P.charged T N pay e ∪ P.fullTips T e (tint M N) ⊆ P.litPages M N e :=
    union_subset (fun _ hk => (lit.info l vis hk).1) (tips_lit live)
  have dis := (P.tips_disjoint T (tint M N) N e).mono_left (filter_subset (fun K => pay K = e) (P.chords T N))
  rw [← sum_union (show Disjoint (P.charged T N pay e) (P.fullTips T e (tint M N)) from dis)]
  apply R.bright_cap l ev he _ ((card_le_card sub).trans small)
  intro K hk
  obtain ⟨mem,ek,_⟩ := mem_litPages.mp (sub hk)
  exact ⟨mem,ek⟩

/-- All red books use the same choice of insertion deductions. A
receiver may use a different supply of budget in its removal block. -/
theorem HubPlan.bright_red {test : Word m → Prop} {amount : ℚ}
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0) (on : x.1 e = true) (off : N e = false)
    (cap : amount + ∑ K ∈ P.fullTips T e (tint x.1 N), P.pagePrice a b K ≤ P.budget a b e)
    (sub : ∀ X, test X → ∀ i, X i = true → tint x.1 N i = true)
    (back : ∀ X, test X → P.Backed T e X) :
    P.Offer T a b e x.1 N amount test := by
  have live : tint x.1 N e = true := Bool.or_eq_true_iff.mpr (.inl on)
  obtain ⟨s,pins⟩ := (optimal_avoid hx T).pivots he on live
  refine R.offer_red l ev he hx px (s := s) on off (fun _ hk => fullTips_at hk)
    (fun K hk => (pins K hk).2.2.1) (fun K hk => (pins K hk).2.2.2) cap back ?_
  exact fun X h => tips_cover (fun K hk => ⟨(pins K hk).1,(pins K hk).2.1⟩)
    (tips_mono (sub X h))

end TriangleFree.Forest.Model
