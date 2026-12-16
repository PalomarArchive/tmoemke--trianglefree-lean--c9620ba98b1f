-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightReceive

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

/-- The receiving book does not have to respect the deleted internal
join. A dry blue book needs no joins at the hubs or centered tips. -/
structure BrightTest (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (agree : TipTest n m) (J : Fin n → Fin m → Fin m → Prop) (e : Fin m) (X : Word m) :
    Prop where
  mix : ∀ i, X i = M i ∨ X i = N i
  cap : ¬ (M e = false ∧ P.Dry T M e) → P.LocalRoom T e X
  red : ∀ f K, P.RedSend T M N agree f e K → X e = false → X (P.chordOf T K) = true
  blue : ∀ f K, P.BlueSend T M N agree f e K → X e = true → X (P.chordOf T K) = false
  ordinary : P.imports (P.RedSend T M N agree) e = ∅ →
    ¬ (M e = false ∧ N e = true ∧ P.Dry T M e) → P.Respects M N e J X

variable {agree : TipTest n m}

theorem BrightTest.sub (h : P.BrightTest T M N agree J e X) (i) (hi : X i = true) :
    tint M N i = true := by
  rcases h.mix i with r|r <;> simp [tint,← r,hi]

theorem HubPlan.offer_red_receiver (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (hn : ∀ i, G.degree N i ≤ 2) (lit : P.LitCharges T x.1 N pay f)
    (vis : P.VisiblePay T x.1 N pay) (send : P.RedSend T x.1 N agree e f K) :
    P.Offer T a b f x.1 N
      ((∑ L ∈ P.charged T N pay f, P.pagePrice a b L) +
       (∑ L ∈ P.imports (P.RedSend T x.1 N agree) f, P.pagePrice a b L))
      (P.BrightTest T x.1 N agree J f) := by
  have hf := send.2.2.1
  have on := send.2.2.2.2.2.1
  have off := send.2.2.2.2.2.2.1
  rw [R.red_singleton l ev hx px send,sum_singleton]
  refine R.bright_red l ev hf hx px on off (R.red_capacity l ev hx hn send lit vis)
    (fun _ h => h.sub) ?_
  exact fun _ h => R.red_backed l ev hx hn send h.sub (h.cap (by simp [on])) (h.red _ _ send)

theorem HubPlan.offer_dry_receiver (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (hn : G.Feasible N)
    (off : x.1 e = false) (on : N e = true) (dry : P.Dry T x.1 e) :
    P.Offer T a b e x.1 N
      (∑ K ∈ P.imports (P.BlueSend T x.1 N agree) e, P.pagePrice a b K)
      (P.BrightTest T x.1 N agree J e) := by
  refine R.offer_blue_receiver l ev hx px he hn off on dry ?_ (fun _ h => h.sub) ?_
  · intro K hk
    obtain ⟨_,_,send⟩ := mem_filter.mp hk
    exact send.routed.1
  intro X h sel K hk
  obtain ⟨_,f,send⟩ := mem_filter.mp hk
  exact h.blue f K send sel

theorem Offer.restrict {test test' : Word m → Prop} {amount : ℚ}
    (h : P.Offer T a b e M N amount test) (le : ∀ X, test' X → test X) :
    P.Offer T a b e M N amount test' := by
  obtain ⟨c,F,lin,old,pay,hyb⟩ := h
  exact ⟨c,F,lin,old,pay,fun X hx => hyb X (le X hx)⟩

end TriangleFree.Forest.Model
