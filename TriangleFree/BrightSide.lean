-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightDry
public import TriangleFree.DarkSender

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

/-- Pages through f that use an additional incidence at w in the
union. The tip need not be visible from the other endpoint. -/
noncomputable def sidePages (P : Model G β) (M N : Word m) (f : Fin m) (w : Fin n) :=
  P.T.filter fun K => f ∈ K.val ∧ tint M N (spokeId f w K) = true

omit [Fintype β] in
theorem lit_side (link : G.Links f w u) :
    P.litPages M N f ⊆ P.sidePages M N f w := by
  intro K hk
  obtain ⟨mem,fk,vis⟩ := mem_litPages.mp hk
  obtain ⟨_,_,H⟩ := lit_frame link fk
  exact mem_filter.mpr ⟨mem,fk,by rw [H.spoke_id]; exact vis _ H.turn.mem⟩

omit [Fintype β] in
theorem fan_side (link : G.Links f w u) :
    P.fan T (tint M N) f w ⊆ P.sidePages M N f w := by
  intro K hk
  obtain ⟨mem,_,_,_,_,_,F,_⟩ := mem_fan.mp hk
  exact mem_filter.mpr ⟨mem,F.mem,((fan_from link).mp hk).2⟩

theorem HubPlan.private_far (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T) (ne : e ≠ f)
    (h : K ∈ P.fan T X e w) (hl : L ∈ P.T) (fl : f ∈ L.val) :
    spokeId e w K ∉ L.val := by
  obtain ⟨hk,_,out,_,_,_,H,_⟩ := mem_fan.mp h
  rw [H.spoke_id]
  intro hit
  obtain rfl := R.private_spoke l ev H hk he out L hl hit
  simp only [H.eq,mem_insert,mem_singleton] at fl
  rcases fl with eq|rfl|rfl
  · exact ne eq.symm
  · exact out (((link_treeEdges H.F (mem_treeEdges.mp hf).1).mp hf).1)
  exact out (((link_treeEdges H.H (mem_treeEdges.mp hf).1).mp hf).1)

/-- Two private spokes on the sending side and the red receiving
edge leave room for only one other edge at this center. -/
theorem HubPlan.side_small (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : ∀ i, G.degree M i ≤ 2) (hn : ∀ i, G.degree N i ≤ 2)
    (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T) (ne : e ≠ f)
    (link : G.Links f w u) (on : M f = true)
    (two : 2 ≤ (P.fan T (tint M N) e w).card) :
    (P.sidePages M N f w).card ≤ 1 := by
  obtain ⟨I,hI,B,hB,ib⟩ := one_lt_card.mp two
  let t := spokeId e w I
  let s := spokeId e w B
  have ts : t ≠ s := fun eq => ib (R.spoke_inj l ev he he hI hB eq).2.2
  have ft : f ≠ t := fun eq => (P.spoke_removed he hI).2.2 (show t ∈ P.treeEdges T from eq ▸ hf)
  have fs : f ≠ s := fun eq => (P.spoke_removed he hB).2.2 (show s ∈ P.treeEdges T from eq ▸ hf)
  have aux {L : G.Page} (h : L ∈ P.fan T (tint M N) e w) :
      (∃ x, G.Links (spokeId e w L) w x) ∧ (M (spokeId e w L) = true ∨
        N (spokeId e w L) = true) := by
    obtain ⟨_,_,_,_,_,_,H,hg⟩ := mem_fan.mp h
    rw [H.spoke_id]
    exact ⟨⟨_,H.H.symm⟩,Bool.or_eq_true_iff.mp hg⟩
  apply card_le_one.mpr
  intro K hk L hl
  obtain ⟨mk,fk,ok⟩ := mem_filter.mp hk
  obtain ⟨ml,fl,ol⟩ := mem_filter.mp hl
  obtain ⟨i,g,H⟩ := lit_frame link fk
  obtain ⟨j,r,D⟩ := lit_frame link fl
  rw [H.spoke_id] at ok
  rw [D.spoke_id] at ol
  have tg : t ≠ g := fun eq => R.private_far l ev he hf ne hI mk fk (show t ∈ K.val from eq.symm ▸ H.turn.mem)
  have sg : s ≠ g := fun eq => R.private_far l ev he hf ne hB mk fk (show s ∈ K.val from eq.symm ▸ H.turn.mem)
  have fg := H.E.apart H.H.symm H.F.ne.symm
  let A : Finset (Fin m) := {f,t,s,g}
  have count : A.card = 4 := by simp [A,ft,fs,fg,ts,tg,sg]
  have inside (a) (ha : a ∈ A) :
      (∃ x, G.Links a w x) ∧ (M a = true ∨ N a = true) := by
    simp only [A,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨⟨_,link⟩,.inl on⟩
    · exact aux hI
    · exact aux hB
    exact ⟨⟨_,H.H.symm⟩,Bool.or_eq_true_iff.mp ok⟩
  have pos := (Graph.four_distinct (hm w) (hn w) A count inside).2 r _ D.H.symm
    (Bool.or_eq_true_iff.mp ol)
  simp only [A,mem_insert,mem_singleton] at pos
  rcases pos with eq|eq|eq|eq
  · exact (D.H.symm.apart D.E D.F.ne eq).elim
  · exact (R.private_far l ev he hf ne hI ml fl (show t ∈ L.val from eq ▸ D.turn.mem)).elim
  · exact (R.private_far l ev he hf ne hB ml fl (show s ∈ L.val from eq ▸ D.turn.mem)).elim
  subst r
  have same := H.H.symm.right_eq D.H.symm
  rw [same] at H
  exact Subtype.ext (by rw [H.eq,D.eq,H.F.unique D.F])

end TriangleFree.Forest.Model
