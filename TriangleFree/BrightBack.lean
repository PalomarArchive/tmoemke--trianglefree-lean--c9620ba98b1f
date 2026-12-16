-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCap
public import TriangleFree.RuleBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

theorem Needs.frame (l : P.Laws) (h : P.Needs T M N pay e K) :
    ∃ w u v f, Frame K w u v (P.chordOf T K) e f ∧ f ∈ P.treeEdges T := by
  obtain ⟨w,u,v,i,j,F,hi,hj⟩ := h.1.ch l
  have ek := h.2.2.1
  simp only [F.eq,mem_insert,mem_singleton] at ek
  rcases ek with rfl|rfl|rfl
  · exact ((h.1.ch l).not_tree l h.2.1).elim
  · exact ⟨_,_,_,_,F,hj⟩
  exact ⟨_,_,_,_,F.flip,hi⟩

/-- A busy book retaining the missing state keeps at least one demanded
chord, even when the hook was placed on another demanded chord. -/
theorem BookTurns.keep (turns : P.BookTurns T M N pay J) (l : P.Laws)
    (busy : P.Busy T M N pay e) (h : P.Respects M N e J X) (off : X e = false) :
    ∃ K, P.Needs T M N pay e K ∧ X (P.chordOf T K) = true := by
  obtain ⟨K,hk⟩ := busy
  by_cases eq : M (P.chordOf T K) = N (P.chordOf T K)
  · refine ⟨K,hk,?_⟩
    rcases h.1 (P.chordOf T K) with u|u <;>
      rcases hk.2.2.2 with ⟨_,_,on,_⟩|⟨_,_,on⟩ <;> exact by grind
  obtain ⟨L,⟨need,_⟩,v,pair⟩ := turns.hook ⟨hk,eq⟩
  refine ⟨L,need,?_⟩
  have ek := need.2.2.1
  rcases h.2 L need.1.page ek need.1.2 v _ _ pair ek (need.1.ch l).mem with ⟨a,b⟩|⟨a,b⟩
  · rcases need.2.2.2 with ⟨on,_,_⟩|⟨_,_,on⟩
    · simp [off,on] at a
    exact b.trans on
  rcases need.2.2.2 with ⟨_,_,on,_⟩|⟨_,on,_⟩
  · exact b.trans on
  simp [off,on] at a

/-- When the center is marked, the other partner is present on the
side where the demanded chord is being charged. -/
theorem HubPlan.needs_marked (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (hn : ∀ i, G.degree N i ≤ 2) (vis : P.VisiblePay T x.1 N pay)
    (need : P.Needs T x.1 N pay e K) (H : Frame K w u v (P.chordOf T K) e f)
    (hf : f ∈ P.treeEdges T) (mark : 2 ≤ (P.fan T (tint x.1 N) e w).card) :
    Opposite x.1 N e f := by
  have he := need.2.1
  have ne := (R.mark_center l ev (optimal_cap hx) hn H need.1.page he hf need.1.2 mark).right
  rcases need.2.2.2 with ⟨on,off,sel,eq⟩|⟨off,on,sel⟩
  · have newF := vis.unmarked H need.1 he hf sel eq mark
    rw [newF] at ne
    simp [Opposite,on,off,newF,Bool.eq_false_iff.mpr ne]
  have oldF := ((R.chord_partner l ev hx px H need.1.page he hf sel).resolve_left
    (by simp [off])).2
  rw [oldF] at ne
  simp [Opposite,on,off,oldF,Bool.eq_false_iff.mpr ne.symm]

omit [Fintype β] in
theorem Respects.fan_sub (h : P.Respects M N e J X) (T : Finset (Fin n)) (u : Fin n) :
    P.fan T X e u ⊆ P.fan T (tint M N) e u := by
  intro K hk
  obtain ⟨hk,w,out,v,f,g,F,on⟩ := mem_fan.mp hk
  exact mem_fan.mpr ⟨hk,w,out,v,f,g,F,h.sub g on⟩

end TriangleFree.Forest.Model
