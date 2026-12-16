-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PathContinue
public import TriangleFree.DecodeTrack

@[expose] public section

/-!
A return to a positive prefix changes only its active data. To
restart each path, take references at the later price endpoint
and forget the extra levels. The original clean views apply again.
-/
namespace TriangleFree.Search.Position.Continues
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Z : Position W D K} {d q : Port n m → ℝ} {l : ℝ} {A : Assignment n m}
    {c : Port n m → Bool} {t : Fin n → GateTrack m}

theorem endpoint (h : X.Continues Z) (seg : Z.LiveSegment d l)
    {v i} {out : Word m → Fin (k+1) → ZMod 2} {ori}
    (path : X.CleanPath (v,i) out ori) (start : X.PathStart (v,i) out ori) :
    (Z.refresh (seg.keep l seg.positive.le le_rfl)).PathRefs (v,i) out ori := by
  obtain ⟨_,_,_,next,seed,back⟩ := h _ _ _ _ _ path start
  exact back _ (seg.path_refs next.model seed l seg.positive.le le_rfl)

theorem recover_start (h : X.Continues Z) (seg : Z.LiveSegment d l)
    (act : Active X.L X.S X.G q A c) (pos : (X.refresh act).Positive)
    (eq : (X.refresh act).paid = (Z.refresh (seg.keep l seg.positive.le le_rfl)).paid)
    {v i} {out : Word m → Fin (k+1) → ZMod 2} {ori}
    (path : X.CleanPath (v,i) out ori) (start : X.PathStart (v,i) out ori) :
    (X.refresh act).PathStart (v,i) out ori := by
  apply PathRefs.start _ (pos _ path.mark)
  rw [PathRefs,eq]
  exact h.endpoint seg path start

theorem recover (h : X.Continues Z) (seg : Z.LiveSegment d l)
    (act : Active X.L X.S X.G q A c) (pos : (X.refresh act).Positive)
    (eq : (X.refresh act).paid = (Z.refresh (seg.keep l seg.positive.le le_rfl)).paid) :
    X.Continues (X.refresh act) := by
  intro v i k out ori path start
  exact ⟨i,k,out,path.refresh act,h.recover_start seg act pos eq path start,fun _ refs => refs⟩

theorem recover_track (h : X.Continues Z) (track : X.Tracked t) (seg : Z.LiveSegment d l)
    (act : Active X.L X.S X.G q A c) (pos : (X.refresh act).Positive)
    (eq : (X.refresh act).paid = (Z.refresh (seg.keep l seg.positive.le le_rfl)).paid) :
    (X.refresh act).Tracked t := by
  refine ⟨?_,fun v => (track.locally v).refresh act,track.marked,track.off⟩
  intro v i p z tracked
  obtain ⟨k,out,path,start,hz⟩ := track.paths v i p z tracked
  exact ⟨k,out,path.refresh act,h.recover_start seg act pos eq path start,hz⟩

end TriangleFree.Search.Position.Continues
