-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightBack

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

/-- Both sides of a selected charged page have room. Only the central
side can need a turn. At that side, either the union already has at
most one leaf spoke or the marked pair keeps the other partner on. -/
theorem HubPlan.bright_backed (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (hn : ∀ i, G.degree N i ≤ 2) (vis : P.VisiblePay T x.1 N pay)
    (turns : P.BookTurns T x.1 N pay J) (busy : P.Busy T x.1 N pay e)
    (h : P.BookHybrid T x.1 N e J X) : P.Backed T e X := by
  intro off
  obtain ⟨K,need,sel⟩ := turns.keep l busy h.1 off
  obtain ⟨w,u,v,f,H,hf⟩ := need.frame l
  have he := need.2.1
  have hk := need.1.page
  have ek := H.swap.mem
  refine ⟨⟨K,mem_routed.mpr ⟨mem_chords.mpr ⟨hk,w,u,v,_,e,f,H,he,hf,sel⟩,ek⟩⟩,?_⟩
  intro _ i j link
  have hu := (H.inside he hf).2.1
  rcases H.F.cases_ends link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_contra! hbig
    have mark := hbig.trans_le (card_le_card (h.1.fan_sub T _))
    have opp := R.needs_marked l ev hx px hn vis need H hf mark
    have join := turns.center H hf need mark opp
    have present : X f = true := by
      rcases h.1.2 K hk ek need.1.2 _ _ _ join ek H.turn.mem with ⟨a,b⟩|⟨a,b⟩
      · have diff := opp.1
        rw [← a,off] at diff
        exact b.trans (opp.2.1.trans (by cases hh : N e <;> simp_all only [ne_eq,not_true_eq_false]))
      have diff := opp.1
      rw [← a,off] at diff
      exact b.trans (opp.2.2.trans (by cases hh : x.1 e <;> simp_all only [ne_eq,not_true_eq_false]))
    exact (h.2 K hk ek f H.turn.mem _ _ _ H.F H.H hu present).not_gt hbig
  exact h.2 K hk ek _ H.mem _ _ _ H.F.symm H.E.symm hu sel

end TriangleFree.Forest.Model
