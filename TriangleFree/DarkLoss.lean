-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkOutgoing

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {agree : TipTest n m}

/-- A test on a single missing book. In the empty case every chord and
both leaf spokes at the opposite end would all be exposed, so at most
one such spoke may coexist with that chord. Otherwise only joins at
tips with opposite signs are needed. -/
structure DarkTest (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (agree : TipTest n m) (e : Fin m) (X : Word m) : Prop where
  mix : ∀ i, X i = M i ∨ X i = N i
  cap : ¬P.Dry T M e → P.LocalRoom T e X
  dry : P.Dry T M e → ∀ {K w u v c f}, Frame K w u v c e f → K ∈ P.T →
    f ∈ P.treeEdges T → X c = true → (P.fan T X e w).card ≤ 1
  join : ¬P.Dry T M e → ∀ {K w u v c f}, Frame K w u v c e f → K ∈ P.T →
    f ∈ P.treeEdges T → M c = M f → N c = N f → ¬agree u c f → X c = X f

theorem DarkTest.mark (test : P.DarkTest T M N agree e X)
    (big : 2 ≤ (P.fan T X e w).card) : 2 ≤ (P.fan T (tint M N) e w).card := by
  apply big.trans
  apply card_le_card
  intro L h
  obtain ⟨hl,x,out,y,r,g,J,on⟩ := mem_fan.mp h
  refine mem_fan.mpr ⟨hl,x,out,y,r,g,J,?_⟩
  rcases test.mix g with h|h <;> simp [tint,← h,on]

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

variable (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (miss : x.1 e = false) (off : N e = false)
    (test : P.DarkTest T x.1 N agree e X) (over : P.Overloaded T e X)
    (on : X (P.chordOf T K) = true)
include hx px miss off test over on

theorem HubPlan.red_loss (old : K ∈ P.routed T x.1 e) :
    K ∈ P.exports (P.RedSend T x.1 N agree) e ∧ X (P.coedge T e K) = false := by
  obtain ⟨ch,ek⟩ := mem_routed.mp old
  obtain ⟨w,u,v,f,H,hf⟩ := chord_frame_at l ch he ek
  have hk := (mem_chords.mp ch).1
  have sel := (P.chordOf_spec l ch).2
  have oldF := (R.chord_partner l ev hx px H hk he hf sel).resolve_left
    (fun h => Bool.false_ne_true (miss.symm.trans h.1)) |>.2
  have wet : ¬P.Dry T x.1 e := fun dry => notMem_empty K (dry.1 ▸ old)
  obtain ⟨big,gone⟩ := (test.cap wet).overload over H hk he hf on
  have goneF : N f = false := by
    rcases test.mix f with h|h
    · simp [oldF,gone] at h
    exact h.symm.trans gone
  refine ⟨mem_filter.mpr ⟨hk,f,hk,he,hf,miss,off,oldF,goneF,w,u,v,_,H,sel,
    test.mark big,?_⟩,by rwa [H.coedge l he hf]⟩
  cases new : N (P.chordOf T K)
  · right
    by_contra diff
    have eq := test.join wet H hk hf (sel.trans oldF.symm) (new.trans goneF.symm) diff
    simp [on,gone] at eq
  exact Or.inl rfl

theorem HubPlan.blue_loss (cap : ∀ i, G.degree N i ≤ 2) (new : K ∈ P.charged T N (P.darkChoice T x.1 N) e)
    (cold : x.1 (P.chordOf T K) = false) :
    K ∈ P.exports (P.BlueSend T x.1 N agree) e := by
  have cand := R.dark_absent l ev hx px miss off new
  have ch := (mem_charged.mp new).1
  obtain ⟨w,u,v,f,H,hf⟩ := chord_frame_at l ch he cand.2.1
  have hk := (mem_chords.mp ch).1
  have sel := (P.chordOf_spec l ch).2
  have wet : ¬P.Dry T x.1 e := by
    intro dry
    apply over.2
    intro y z hy
    rcases H.F.cases_ends hy with ⟨rfl,_⟩|⟨_,rfl⟩
    · exact test.dry dry H hk hf on
    have sub : P.fan T X e v ⊆ P.fan T N e v := by
      intro L h
      obtain ⟨hl,j,out,i,r,s,J,active⟩ := mem_fan.mp h
      rcases test.mix s with old|new'
      · have mem : L ∈ P.fan T x.1 e v := J.fan_iff.mpr ⟨hl,out,old.symm.trans active⟩
        exact (notMem_empty L (dry.2 _ _ H.F.symm ▸ mem)).elim
      exact J.fan_iff.mpr ⟨hl,out,new'.symm.trans active⟩
    exact (card_le_card sub).trans
      (R.room l ev cap he H.F.symm H.E.symm sel (H.inside he hf).2.1)
  have gone := ((test.cap wet).overload over H hk he hf on).2
  have newF := cand.2.2.2.2 cold wet f hf H.turn.mem (H.H.apart H.F H.E.ne)
  have oldF := (R.other_dry l ev he hx px H hk hf miss cold wet).1
  refine mem_filter.mpr ⟨hk,f,hk,he,hf,miss,off,oldF,newF,wet,w,u,v,_,H,cold,sel,?_⟩
  by_contra diff
  have eq := test.join wet H hk hf (cold.trans oldF.symm) (sel.trans newF.symm) diff
  simp [on,gone] at eq

end TriangleFree.Forest.Model
