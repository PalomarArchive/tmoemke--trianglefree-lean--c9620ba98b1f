-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightSide
public import TriangleFree.BrightChart

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

variable {agree : TipTest n m}

theorem RedSend.not_lit (send : P.RedSend T M N agree e f K) : K ∉ P.litPages M N f := by
  obtain ⟨_,_,_,absent,off,_,_,_,_,_,_,H,_⟩ := send
  intro hk
  have vis := (mem_litPages.mp hk).2.2 _ H.swap.mem
  simp [tint,absent,off] at vis

theorem RedSend.chord (send : P.RedSend T M N agree e f K) (l : P.Laws) :
    ∃ w u v, Frame K w u v (P.chordOf T K) e f ∧ 2 ≤ (P.fan T (tint M N) e w).card := by
  have sel := (mem_routed.mp send.routed.1).1
  obtain ⟨_,he,hf,_,_,_,_,w,u,v,c,H,_,mark,_⟩ := send
  have ch : P.ChordAt T K c := ⟨w,u,v,e,f,H,he,hf⟩
  rw [← ch.unique l (P.chordOf_spec l sel).1]
  exact ⟨w,u,v,H,mark⟩

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
include R l ev hx px

theorem HubPlan.red_singleton (send : P.RedSend T x.1 N agree e f K) :
    P.imports (P.RedSend T x.1 N agree) f = {K} := by
  have hf := send.2.2.1
  have on := send.2.2.2.2.2.1
  have one := card_le_one.mp (R.present l ev hx px hf on)
  ext I
  constructor
  · intro h
    obtain ⟨_,_,s⟩ := mem_filter.mp h
    exact mem_singleton.mpr (one _ s.routed.1 _ send.routed.1)
  intro h
  obtain rfl := mem_singleton.mp h
  exact mem_filter.mpr ⟨send.1,e,send⟩

omit px in
theorem HubPlan.red_capacity (hn : ∀ i, G.degree N i ≤ 2)
    (send : P.RedSend T x.1 N agree e f K) (lit : P.LitCharges T x.1 N pay f)
    (vis : P.VisiblePay T x.1 N pay) :
    (∑ L ∈ P.charged T N pay f, P.pagePrice a b L) + P.pagePrice a b K +
      (∑ L ∈ P.fullTips T f (tint x.1 N), P.pagePrice a b L) ≤ P.budget a b f := by
  obtain ⟨w,u,v,H,mark⟩ := send.chord l
  have he := send.2.1
  have hf := send.2.2.1
  have on := send.2.2.2.2.2.1
  have live : tint x.1 N f = true := Bool.or_eq_true_iff.mpr (.inl on)
  have room := R.side_small l ev (optimal_cap hx) hn he hf (H.F.apart H.H H.E.ne.symm) H.H on mark
  let A := P.charged T N pay f
  let B := P.fullTips T f (tint x.1 N)
  have sub : A ∪ B ⊆ P.litPages x.1 N f :=
    union_subset (fun _ hk => (lit.info l vis hk).1) (tips_lit live)
  have small := (card_le_card (sub.trans (lit_side H.H))).trans room
  have miss : K ∉ A ∪ B := fun hk => send.not_lit (sub hk)
  have dis : Disjoint A B := (P.tips_disjoint T (tint x.1 N) N f).mono_left
    (filter_subset (fun L => pay L = f) (P.chords T N))
  have cap := R.bright_cap l ev hf (U := insert K (A ∪ B)) (by
    intro I hi
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨send.1,H.turn.mem⟩
    obtain ⟨mem,fi,_⟩ := mem_litPages.mp (sub h)
    exact ⟨mem,fi⟩) (by rw [card_insert_of_notMem miss]; omega)
  rw [sum_insert miss,sum_union dis] at cap
  rwa [add_comm _ (P.pagePrice a b K),add_assoc]

omit px in
theorem HubPlan.red_backed (hn : ∀ i, G.degree N i ≤ 2)
    (send : P.RedSend T x.1 N agree e f K)
    (sub : ∀ i, X i = true → tint x.1 N i = true) (room : P.LocalRoom T f X)
    (sep : X f = false → X (P.chordOf T K) = true) : P.Backed T f X := by
  obtain ⟨w,u,v,H,mark⟩ := send.chord l
  have he := send.2.1
  have hf := send.2.2.1
  have on := send.2.2.2.2.2.1
  have cap := R.side_small l ev (optimal_cap hx) hn he hf (H.F.apart H.H H.E.ne.symm) H.H on mark
  intro off
  refine ⟨⟨K,routed_on l send.routed.1 (sep off)⟩,?_⟩
  intro _ i j link
  rcases H.H.cases_ends link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply le_trans _ cap
    apply card_le_card
    apply Subset.trans _ (fan_side (T := T) H.H)
    intro I hi
    obtain ⟨mem,_,out,_,_,_,D,sel⟩ := mem_fan.mp hi
    exact D.fan_iff.mpr ⟨mem,out,sub _ sel⟩
  exact room K send.1 H.turn.mem _ H.mem _ _ _ H.H.symm H.E (H.inside he hf).2.2 (sep off)

end TriangleFree.Forest.Model
