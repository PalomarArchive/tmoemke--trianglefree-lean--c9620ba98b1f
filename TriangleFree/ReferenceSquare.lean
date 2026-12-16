-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookReplacement

@[expose] public section

/-! Two complete tips exhaust the degree at both hubs. Either tip
can be a leaf, or its two sides can be a partner and a selected chord.
The routed pages and the selected leaf pages together give the two
tips, and the leaf sets on the two sides are identical. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w y : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g s t : Fin m} {K L M : G.Page}
    {X : Word m} {x : Word m × β}

theorem Frame.square_only (H : Frame K w u v e f g) (J : Frame L y u v e s t)
    (ne : L ≠ K) (cap : ∀ i, G.degree X i ≤ 2) (off : X e = false)
    (hf : X f = true) (hg : X g = true) (hs : X s = true) (ht : X t = true)
    (em : e ∈ M.val) (active : ∃ c ∈ M.val, X c = true) :
    M = K ∨ M = L := by
  by_contra! diff
  obtain ⟨z,r,c,hr,hc,eq⟩ := H.E.spokes M em
  have B : Frame M z u v e c r :=
    ⟨H.E,hc.symm,hr.symm,by rw [eq,pair_comm r c]⟩
  have wy := H.tips_ne J ne.symm
  have wz := H.tips_ne B diff.1.symm
  have yz := J.tips_ne B diff.2.symm
  obtain ⟨q,hq,on⟩ := active
  simp only [eq,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact Bool.false_ne_true (off.symm.trans on)
  · exact G.slim_paint cap u w y z wy wz yz ((H.H.symm.paint X).trans hg)
      ((J.H.symm.paint X).trans ht) ((hr.paint X).trans on)
  · exact G.slim_paint cap v w y z wy wz yz ((H.F.symm.paint X).trans hf)
      ((J.F.symm.paint X).trans hs) ((hc.paint X).trans on)

theorem HubPlan.complete_tip (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (H : Frame K w u v e f g) (hk : K ∈ P.T)
    (hf : X f = true) (hg : X g = true) :
    K ∈ P.routed T X e ∪ P.fan T X e u := by
  rcases R.classify l ev H hk he with ⟨out,_⟩ | ⟨ef,_⟩ | ⟨eg,_⟩
  · exact mem_union_right _ (H.fan_iff.mpr ⟨hk,out,hg⟩)
  · exact mem_union_left _ (mem_routed.mpr
      ⟨mem_chords.mpr ⟨hk,v,w,u,g,e,f,H.turn,he,ef,hg⟩,H.mem⟩)
  · exact mem_union_left _ (mem_routed.mpr
      ⟨mem_chords.mpr ⟨hk,u,w,v,f,e,g,H.swap,he,eg,hf⟩,H.mem⟩)

theorem HubPlan.reference_square (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (sh : P.Shared e) (off : x.1 e = false)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (hf : x.1 f = true) (hg : x.1 g = true) :
    ∃ L ∈ P.T, L ≠ K ∧ ∃ y s t, y ≠ w ∧ Frame L y u v e s t ∧
      x.1 s = true ∧ x.1 t = true ∧ P.fan T x.1 e u = P.fan T x.1 e v ∧
      P.routed T x.1 e ∪ P.fan T x.1 e u = {K,L} := by
  obtain ⟨L,hl,ne,y,s,t,yw,J,hs,ht⟩ :=
    H.forced_square ev l.pages hk (sh.strong l) hx px off hf hg
  have cap (i) : G.degree x.1 i ≤ 2 := by
    have le : G.degree x.1 i + P.O.load x.2 i + 0 ≤ 2 := hx.2 i
    linarith only [le,P.O.nonneg x.2 i]
  have only := fun (M : G.Page) (em : e ∈ M.val) (ac : ∃ c ∈ M.val, x.1 c = true) =>
    H.square_only J ne cap off hf hg hs ht em ac
  have leaf {z : Fin n} {M : G.Page} (hm : M ∈ P.fan T x.1 e z) : M = K ∨ M = L := by
    obtain ⟨_,_,_,_,_,c,B,on⟩ := mem_fan.mp hm
    exact only M B.mem ⟨c,B.turn.mem,on⟩
  refine ⟨L,hl,ne,y,s,t,yw,J,hs,ht,?_,?_⟩
  · ext M
    by_cases active : M = K ∨ M = L
    · rcases active with rfl|rfl
      · simp only [H.fan_iff,H.flip.fan_iff,hf,hg]
      · simp only [J.fan_iff,J.flip.fan_iff,hs,ht]
    exact iff_of_false (fun h => active (leaf h)) (fun h => active (leaf h))
  · ext M
    simp only [mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (route|spoke)
      · obtain ⟨chord,em⟩ := mem_routed.mp route
        obtain ⟨ch,on⟩ := P.chordOf_spec l chord
        exact only M em ⟨_,ch.mem,on⟩
      exact leaf spoke
    · rintro (rfl|rfl)
      · exact mem_union.mp (R.complete_tip l ev he H hk hf hg)
      · exact mem_union.mp (R.complete_tip l ev he J hl hs ht)

end TriangleFree.Forest.Model
