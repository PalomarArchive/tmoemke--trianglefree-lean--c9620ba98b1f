-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightBound
public import TriangleFree.BrightPages
public import TriangleFree.MarkLeafSafe
public import TriangleFree.MarkCreditGate

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

omit [Fintype β] in
theorem tips_lit (live : tint M N e = true) :
    P.fullTips T e (tint M N) ⊆ P.litPages M N e := by
  intro K hk
  obtain ⟨hl,_⟩ := tips_leaf (fun _ x => x) live hk
  exact mem_litPages.mpr ⟨hl.1,(fullTips_at hk).2,hl.2.1⟩

omit [Fintype β] in
theorem tips_mono (sub : ∀ i, M i = true → N i = true) :
    P.fullTips T e M ⊆ P.fullTips T e N := by
  have side (u) : P.fan T M e u ⊆ P.fan T N e u := by
    intro K hk
    obtain ⟨hk,w,out,v,f,g,F,on⟩ := mem_fan.mp hk
    exact mem_fan.mpr ⟨hk,w,out,v,f,g,F,sub _ on⟩
  exact inter_subset_inter (side _) (side _)

theorem tips_disjoint (P : Model G β) (T : Finset (Fin n)) (M N : Word m) (e : Fin m) :
    Disjoint (P.chords T N) (P.fullTips T e M) := by
  refine disjoint_left.mpr fun K ch hk => ?_
  have hi := (mem_inter.mp hk).1
  obtain ⟨h,w,out,v,f,g,H,on⟩ := mem_fan.mp hi
  obtain ⟨_,p,q,r,c,i,j,F,ai,aj,sel⟩ := mem_chords.mp ch
  exact disjoint_left.mp (P.chords_disjoint_fan T (tint M N) e (G.edge e).1)
    (mem_chords.mpr ⟨h,p,q,r,c,i,j,F,ai,aj,Bool.or_eq_true_iff.mpr (.inr sel)⟩)
    (mem_fan.mpr ⟨h,w,out,v,f,g,H,Bool.or_eq_true_iff.mpr (.inl on)⟩)

/-- Select one fixed missing spoke of each completed tip in a larger
word. In the red case that word is the union. In the blue case it is
the old word. -/
theorem AvoidBundle.pivots (avoid : P.AvoidBundle T M) (he : e ∈ P.treeEdges T)
    (on : M e = true) (live : tint M N e = true) :
    ∃ s : G.Page → Fin m, ∀ K ∈ P.fullTips T e (tint M N),
      s K ∈ K.val ∧ s K ≠ e ∧ M (s K) = false ∧ N (s K) = true := by
  have aux (K) (hk : K ∈ P.fullTips T e (tint M N)) :
      ∃ i ∈ K.val, i ≠ e ∧ M i = false ∧ N i = true := by
    obtain ⟨mem,ek,vis⟩ := mem_litPages.mp (tips_lit live hk)
    obtain ⟨i,ki,miss⟩ := not_forall.mp (avoid K ⟨mem,e,ek,he⟩) |>.imp fun _ h => not_imp.mp h
    exact ⟨i,ki,fun eq => miss (eq.symm ▸ on),Bool.eq_false_iff.mpr miss,
      (Bool.or_eq_true_iff.mp (vis _ ki)).resolve_left miss⟩
  let _ : Nonempty (Fin m) := ⟨e⟩
  choose! s hit using aux
  exact ⟨s,hit⟩

omit [Fintype β] in
theorem tips_cover {s : G.Page → Fin m} {A : Finset G.Page}
    (pins : ∀ K ∈ A, s K ∈ K.val ∧ s K ≠ e)
    (sub : P.fullTips T e X ⊆ A) :
    ∀ K ∈ P.fullTips T e X, K ∈ A ∧ X (s K) = true := by
  intro K hk
  obtain ⟨left,right⟩ := mem_inter.mp hk
  obtain ⟨_,_,_,f,g,H⟩ := fan_frame (G.links_edge e) (mem_union_left _ left)
  obtain ⟨hit,ne⟩ := pins K (sub hk)
  refine ⟨sub hk,?_⟩
  simp only [H.eq,mem_insert,mem_singleton] at hit
  rcases hit.resolve_left ne with eq|eq
  · rw [eq]
    exact (H.flip.fan_iff.mp right).2.2
  rw [eq]
  exact (H.fan_iff.mp left).2.2

end TriangleFree.Forest.Model
