-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LivePhase
public import TriangleFree.LiveGuard
public import TriangleFree.LiveDefects

@[expose] public section

/-!
Every charge that vanishes at the end of a search belongs to a row
that was already active at its start. The marks, their labels, and
the original tests are all retained. This applies to every member
of a simultaneous event.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k i j l : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y V U : Position W D K} {a b : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {hy : Y.bits b ≠ Y.bits (Y.L.mate b)}
    {Z : Assignment n m}

def OldZero (X Y : Position W D K) : Prop :=
  ∀ g ∈ Y.L.groups, ∀ p ∈ g, Y.p p = 0 →
    g ∈ X.L.groups ∧ (∀ r ∈ g, Y.B.frame.lab r = X.B.frame.lab r) ∧
      g.image Y.B.frame.lab ∈ X.H

theorem PhasePath.old_zero (path : X.PhasePath a bad Y b hy i k)
    (walk : Y.Guided b V l) (nonempty : l ≠ 0) : X.OldZero V := by
  intro g hg p hp zero
  have keep : V.B.frame.lab = Y.B.frame.lab := by
    obtain ⟨_,_,rfl⟩ := walk.trace.as_refresh
    rfl
  rw [walk.trace.layout] at hg
  rcases path.provenance g hg with ⟨old,eq⟩ | ⟨U,alt⟩
  · have same : ∀ r ∈ g, V.B.frame.lab r = X.B.frame.lab r := by
      rw [keep]; exact eq
    refine ⟨old,same,?_⟩
    rw [Finset.image_congr same]
    exact X.B.frame.old _ old
  exact ((walk.safe alt nonempty p hp).ne' zero).elim

structure Expired (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (Y : Position W D K) : Prop where
  last : X.AtExpiry a bad Y
  previous : X.OldZero Y
  zero : ∃ g ∈ Y.L.groups, ∃ p ∈ g, Y.p p = 0

theorem Expired.old_group (h : X.Expired a bad Y) :
    ∃ g ∈ X.L.groups, ∃ p ∈ g, Y.p p = 0 ∧ g.image Y.B.frame.lab ∈ X.H := by
  obtain ⟨g,hg,p,hp,zero⟩ := h.zero
  have old := h.previous g hg p hp zero
  exact ⟨g,old.1,p,hp,zero,old.2.2⟩

theorem LiveRun.classify (run : X.LiveRun a bad U i k) :
    X.RepairedAt a bad U ∨ X.Expired a bad U := by
  cases run with
  | @expires Y V b hy _ _ l path tr guided _ _ last =>
    have nonempty : l ≠ 0 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := last
      omega
    obtain ⟨P,j,h,d,t,seg,tj,q,vanish,eq,_⟩ := last
    refine .inr ⟨⟨P,b,h,d,t,seg,q,path.fixed.trans (tj.fixed h),vanish,eq⟩,
      path.old_zero guided nonempty,?_⟩
    obtain ⟨p,⟨g,hg,hp⟩,_,z⟩ := vanish
    rw [eq]
    exact ⟨g,hg,p,hp,z⟩
  | @repair _ _ _ _ hv _ _ _ _ _ path tr _ _ _ next event act h =>
    exact .inl (next.repaired path.origin.toReady (path.fixed.trans (tr.fixed hv)) act h
      (event.imp And.right And.right))

/-- The state before any release of an older charge. A repair can
return to the preceding layout if it already hits at insertion. -/
def Completed (X : Position W D K) (a : Port n m ⊕ Port n m)
    (bad : X.bits a ≠ X.bits (X.L.mate a)) (Y V : Position W D K) : Prop :=
  X.RepairedAt a bad Y ∧ X.Resolved a bad V ∧ V.Between ∧ V.value = Y.value ∧
    (V = Y ∨ V.H.card + 1 = Y.H.card)

theorem LiveRun.close (run : X.LiveRun a bad Y i k) (ready : X.Ready a bad) :
    (∃ V, X.Completed a bad Y V) ∨ X.Expired a bad Y := by
  refine run.classify.imp_left fun rep => ?_
  obtain ⟨V,repair,pos,wit,eq,old⟩ := rep.close ready run.witnessed
  exact ⟨V,rep,repair,⟨pos,wit,repair.agree⟩,eq,old⟩

theorem Eligible.first_phase (h : X.Eligible a bad) (feas : Feasible W D Z)
    (empty : X.L.groups = ∅) :
    ∃ Y V i k, X.LiveRun a bad Y i k ∧ X.Completed a bad Y V ∧
      V.value ≤ X.value ∧ i ≤ n*m ∧ k ≤ (i+1)*width n m := by
  obtain ⟨Y,i,k,run⟩ := (PhasePath.start h).complete feas
  rcases run.close h.toReady with ⟨V,done⟩ | expire
  · exact ⟨Y,V,i,k,run,done,done.2.2.2.1.trans_le run.descent.1,run.stack.length,run.bound⟩
  obtain ⟨g,hg,_⟩ := expire.old_group
  simp [empty] at hg

end TriangleFree.Search.Position
