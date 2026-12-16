-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathAcross
public import TriangleFree.LiveHistory

@[expose] public section

/-!
For each clean path in the older state there is an extension in
the newer one. A reference at *any* score for the extended path
is a reference for the old path. This includes references obtained
after a later sequence of releases.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {T : X.L.Round k} {r : Port n m}

def Continues (X Y : Position W D K) :=
  ∀ (v : Fin n) (i : Fin m) (h : ℕ) (out : Word m → Fin (h+1) → ZMod 2) (ori : Word m → Bool),
    X.CleanPath (v,i) out ori → X.PathStart (v,i) out ori →
    ∃ (j : Fin m) (l : ℕ) (next : Word m → Fin (l+1) → ZMod 2),
      Y.CleanPath (v,j) next ori ∧ Y.PathStart (v,j) next ori ∧
      ∀ Z : Position W D K, Z.PathRefs (v,j) next ori → Z.PathRefs (v,i) out ori

namespace Continues

theorem refl (X : Position W D K) : X.Continues X :=
  fun _ i h out _ path start => ⟨i,h,out,path,start,fun _ refs => refs⟩

theorem trans (a : X.Continues Y) (b : Y.Continues Z) : X.Continues Z := by
  intro v i h out ori path start
  obtain ⟨j,l,f,p,s,r⟩ := a _ _ _ _ _ path start
  obtain ⟨u,k,g,q,t,e⟩ := b _ _ _ _ _ p s
  exact ⟨u,k,g,q,t,fun W refs => r W (e W refs)⟩

end Continues

theorem Trace.continues (tr : X.Trace Y k) (pos : Y.Positive) : X.Continues Y := by
  intro v i h out ori path start
  obtain ⟨_,act,rfl⟩ := tr.as_refresh
  exact ⟨i,h,out,path.refresh act,(tr.path_refs path.model start).start
    (pos _ path.mark),fun _ refs => refs⟩

theorem Step.continues (step : X.Step T Y r) (pos : X.Positive) : X.Continues Y := by
  intro v i h out ori path start
  rcases step.site_dichotomy v i with away | ⟨s,hs,child⟩
  · exact ⟨i,h,out,step.unchanged_path path pos away,
      step.path_survives path.model start.refs pos away,fun _ refs => refs⟩
  refine ⟨s.i,h+1,_,step.extend_path path pos hs child,
    step.path_extends path.model start.refs pos hs child,?_⟩
  intro Z refs l b
  obtain ⟨U,hu,hz,eq⟩ := refs l.castSucc b
  refine ⟨U,hu,fun a ha => ?_,?_⟩
  · rw [← Y.over_old (v,s.i) out a U]
    exact hz a.castSucc ha
  rw [← Y.over_branch (v,s.i) out ori l U]
  exact eq

theorem Continues.switch (pos : X.Positive) {A c} (act : Active X.L X.S X.G X.p A c) :
    X.Continues (X.refresh act) := by
  have eq : (X.refresh act).paid = X.paid := by
    funext w U
    rw [paid,paid,(X.refresh act).payment.full,X.payment.full]
    rfl
  intro v i h out ori path start
  refine ⟨i,h,out,path.refresh act,PathRefs.start ?_ (pos _ path.mark),fun _ refs => refs⟩
  rw [PathRefs,eq]
  exact start.refs

theorem PaidPath.continues (hist : X.PaidPath Z) : X.Continues Z := by
  induction hist with
  | start => exact .refl _
  | switch prev act ih => exact ih.trans (.switch prev.positive act)
  | move _ tr pos ih => exact ih.trans (tr.continues pos)
  | insert prev step tr pos ih =>
    exact (ih.trans (step.continues prev.positive)).trans (tr.continues pos)

end TriangleFree.Search.Position
