-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCap
public import TriangleFree.StarVisible

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

/-- The prescribed pages through e seen in the union. -/
noncomputable def litPages (P : Model G β) (M N : Word m) (e : Fin m) :=
  P.T.filter fun K => e ∈ K.val ∧ ∀ i ∈ K.val, tint M N i = true

omit [Fintype β] in
theorem mem_litPages : K ∈ P.litPages M N e ↔
    K ∈ P.T ∧ e ∈ K.val ∧ ∀ i ∈ K.val, tint M N i = true :=
  mem_filter

theorem lit_frame (link : G.Links e u v) (hit : e ∈ K.val) :
    ∃ f g, Frame K (tipId e K) u v e f g := by
  obtain ⟨z,g,f,hg,hf,eq⟩ := link.spokes K hit
  have H : Frame K z u v e f g := ⟨link,hf.symm,hg.symm,by rw [eq,pair_comm]⟩
  rw [H.tip_id]
  exact ⟨_,_,H⟩

omit [Fintype β] in
/-- The screen at the original edge bounds pages through any copy
of that edge, including a copy reached after several removals. -/
theorem litPages_short {k : ℕ} {H : Graph n k} {edge : Fin m → Fin k}
    {U V : Word k} (P : Model G β) (same : ∀ i, G.edge i = H.edge (edge i))
    (short : H.Short U V) (e : Fin m) :
    (P.litPages (U ∘ edge) (V ∘ edge) e).card ≤ 2 := by
  let A := P.litPages (U ∘ edge) (V ∘ edge) e
  have E := G.links_edge e
  have adj {i p q} (h : G.Links i p q) (on : tint (U ∘ edge) (V ∘ edge) i = true) :
      H.unionAdj U V p q := by
    have link : H.Links (edge i) p q := by unfold Links at h ⊢; rwa [← same]
    rw [unionAdj,link.paint,link.paint]
    exact Bool.or_eq_true_iff.mp on
  rcases A.eq_empty_or_nonempty with nil|⟨K,hk⟩
  · rw [show P.litPages (U ∘ edge) (V ∘ edge) e = ∅ from nil,card_empty]
    decide
  obtain ⟨_,ek,vis⟩ := mem_litPages.mp hk
  apply le_trans _ (short.tips _ _ (adj E (vis _ ek)))
  have inj : Set.InjOn (tipId e) (↑A : Set G.Page) := by
    intro I hi L hl eq
    obtain ⟨f,g,F⟩ := lit_frame E (mem_litPages.mp hi).2.1
    obtain ⟨j,r,D⟩ := lit_frame E (mem_litPages.mp hl).2.1
    rw [eq] at F
    apply Subtype.ext
    rw [F.eq,D.eq,F.F.unique D.F,F.H.unique D.H]
  rw [← card_image_of_injOn inj]
  refine card_le_card ?_
  intro z hz
  obtain ⟨L,hl,rfl⟩ := mem_image.mp hz
  obtain ⟨_,el,vl⟩ := mem_litPages.mp hl
  obtain ⟨_,_,F⟩ := lit_frame E el
  exact mem_filter.mpr ⟨mem_univ _,adj F.H.symm (vl _ F.turn.mem),adj F.F.symm (vl _ F.swap.mem)⟩

omit [Fintype β] in
theorem litPages_bound (P : Model G β) (short : G.Short M N) (e : Fin m) :
    (P.litPages M N e).card ≤ 2 :=
  litPages_short (edge := id) P (fun _ => rfl) short e

end TriangleFree.Forest.Model
