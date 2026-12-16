-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkLeafEnd

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g i j : Fin m} {K L : G.Page} {X Y M N : Word m}

/-- The first edge has color X and the second has color Y. Only
the first may be the tree edge. -/
structure LeafMove (K : G.Page) (X Y : Word m) (t : Fin n) (i j : Fin m) : Prop where
  left : i ∈ K.val
  right : j ∈ K.val
  meetL : (G.edge i).1 = t ∨ (G.edge i).2 = t
  meetR : (G.edge j).1 = t ∨ (G.edge j).2 = t
  li : X i = true
  lo : Y i = false
  ri : Y j = true
  ro : X j = false

omit [Fintype β] in
theorem leaf_meet {h : Fin m} {t s : Fin n} (hit : G.Links h t s) :
    (G.edge h).1 = t ∨ (G.edge h).2 = t := by
  rcases hit with h|h <;> simp [h]

theorem Leaf.move (h : P.Leaf T X Y e K) (he : e ∈ P.treeEdges T)
    (link : G.Links e u v) (sel : X e = true) (avoid : P.AvoidBundle T X)
    (other : P.AvoidBundle T Y) (endAt : G.Page → Fin n)
    (ok : K ∈ P.fan T Y e u ∩ P.fan T Y e v →
      (endAt K = u ∧ K ∉ P.fan T X e u) ∨ (endAt K = v ∧ K ∉ P.fan T X e v)) :
    ∃ t i j, LeafMove K X Y t i j ∧
      (i = e → K ∈ P.fan T Y e u ∩ P.fan T Y e v ∧ endAt K = t) := by
  obtain ⟨hk,vis,w,out,p,q,r,s,H⟩ := h
  obtain ⟨f,g,F⟩ : ∃ f g, Frame K w u v e f g := by
    rcases H.E.cases_ends link with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,H⟩
    exact ⟨_,_,H.flip⟩
  have act : P.Bundle T K := ⟨hk,e,F.mem,he⟩
  have vf : X f = true ∨ Y f = true := Bool.or_eq_true_iff.mp (vis _ F.swap.mem)
  have vg : X g = true ∨ Y g = true := Bool.or_eq_true_iff.mp (vis _ F.turn.mem)
  have excl (a : X f = true) (b : X g = true) : False :=
    avoid K act (by simp [F.eq,sel,a,b])
  by_cases yf : Y f = true
  · by_cases yg : Y g = true
    · have full := mem_inter.mpr
        ⟨(F.fan_iff (P := P) (T := T) (X := Y)).mpr ⟨hk,out,yg⟩,
          F.flip.fan_iff.mpr ⟨hk,out,yf⟩⟩
      have off : Y e = false := Bool.eq_false_iff.mpr fun on =>
        other K act (by simp [F.eq,on,yf,yg])
      rcases ok full with ⟨site,miss⟩|⟨site,miss⟩
      · have xg := Bool.eq_false_iff.mpr fun on : X g = true =>
          miss (F.fan_iff.mpr ⟨hk,out,on⟩)
        exact ⟨u,e,g,⟨F.mem,F.turn.mem,leaf_meet F.E,leaf_meet F.H.symm,sel,off,yg,xg⟩,
          fun _ => ⟨full,site⟩⟩
      have xf := Bool.eq_false_iff.mpr fun on : X f = true =>
        miss (F.flip.fan_iff.mpr ⟨hk,out,on⟩)
      exact ⟨v,e,f,⟨F.mem,F.swap.mem,leaf_meet F.E.symm,leaf_meet F.F.symm,sel,off,yf,xf⟩,
        fun _ => ⟨full,site⟩⟩
    have xg := vg.resolve_right yg
    have xf := Bool.eq_false_iff.mpr (fun on => excl on xg)
    exact ⟨w,g,f,⟨F.turn.mem,F.swap.mem,leaf_meet F.H,leaf_meet F.F,xg,
      Bool.eq_false_iff.mpr yg,yf,xf⟩,fun eq => (F.H.symm.apart F.E F.F.ne eq).elim⟩
  have xf := vf.resolve_right yf
  have xg := Bool.eq_false_iff.mpr (excl xf)
  have yg := vg.resolve_left (by simp [xg])
  exact ⟨w,f,g,⟨F.swap.mem,F.turn.mem,leaf_meet F.F,leaf_meet F.H,xf,
    Bool.eq_false_iff.mpr yf,yg,xg⟩,fun eq => (F.F.symm.apart F.E.symm F.H.ne eq).elim⟩

end TriangleFree.Forest.Model
