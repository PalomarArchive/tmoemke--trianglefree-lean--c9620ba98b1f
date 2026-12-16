-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTraceView

@[expose] public section

/-!
A single stored exposure per level suffices for a whole trace of
actual price segments. At a positive charge a common top-zero lift
protects both orientations. At an initial zero charge the projected
current word itself must carry the references. At expiry the
references still work, even if flexibility at the top is lost for
new maximizers.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m h k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) (p : Port n m)
    (out : Word m → Fin (h+1) → ZMod 2) (ori : Word m → Bool)

def PathStart := ∀ l r, ∃ U, MaxWord (D p.1) (X.paid p.1) U ∧
  (∀ s, l ≤ s → out U s = 0) ∧ branchBit out ori l U = r ∧
  (X.p p = 0 → X.B.f p.1 U = X.A p.1)

variable {X p out ori} {Y : Position W D K} {q d : Port n m → ℝ}
    {t : ℝ} {A : Assignment n m} {c : Port n m → Bool}

theorem PathStart.refs (seed : X.PathStart p out ori) : X.PathRefs p out ori := by
  intro l r
  obtain ⟨U,hu,h0,hr,_⟩ := seed l r
  exact ⟨U,hu,h0,hr⟩

theorem PathRefs.start (refs : X.PathRefs p out ori) (pos : 0 < X.p p) :
    X.PathStart p out ori := by
  intro l r
  obtain ⟨U,hu,h0,hr⟩ := refs l r
  exact ⟨U,hu,h0,hr,fun h => (pos.ne' h).elim⟩

theorem PathModel.refresh (path : X.PathModel p out ori) (act : Active X.L X.S X.G q A c) :
    (X.refresh act).PathModel p out ori := by
  refine ⟨path.mark,path.top,fun l => ?_⟩
  obtain ⟨V⟩ := path.views l
  exact ⟨⟨V.view,V.base,V.tests,V.ref,V.fees,V.left,V.right,V.exterior,V.ne,V.pair,
    V.nested,V.off,V.linear,V.read,V.child,V.nonneg,V.lower,V.frozen,V.exchange,V.fiber⟩⟩

theorem LiveSegment.keep_reference (seg : X.LiveSegment d t) (v : Fin n) (U : Word m)
    (peak : MaxWord (D v) (X.paid v) U) (same : X.B.f v U = X.A v)
    (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    MaxWord (D v) ((X.refresh (seg.keep s hs hst)).paid v) U := by
  have full := ((X.payment.fiber v).tight peak).2
  rw [same] at full
  refine ⟨peak.1,fun Z hz =>
    (((X.refresh (seg.keep s hs hst)).payment.fiber v).bound Z hz).trans ?_⟩
  have le := (seg.keep s hs hst).peak v
  have dom : X.B.f v Z ∈ X.S v := by
    rw [X.B.dom]
    exact Finset.mem_image_of_mem _ hz
  refine (le.2 _ dom).trans_eq ?_
  rw [X.along_current,X.along_paid,same,motion,paid,← full]
  rfl

theorem LiveSegment.path_refs (seg : X.LiveSegment d t) (path : X.PathModel p out ori)
    (seed : X.PathStart p out ori) (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (X.refresh (seg.keep s hs hst)).PathRefs p out ori := by
  intro l r
  rcases (X.now.funds.nonneg p path.mark).eq_or_lt with zero | pos
  · obtain ⟨U,hu,h0,hr,atA⟩ := seed l r
    exact ⟨U,seg.keep_reference _ U hu (atA zero.symm) s hs hst,h0,hr⟩
  obtain ⟨Z,hz,off,keep⟩ := seg.common p path.mark
  have top : out Z (Fin.last h) = 0 := by rw [path.top Z hz.1,off]; rfl
  obtain ⟨U,hu,eq,h0,hr⟩ := path_references_at (path.flex seed.refs pos) hz top l r
  exact ⟨U,same_fiber_step (G := fun V => s * pay (fun i => d (p.1,i)) V)
    hz (keep s hs hst) hu eq (fun V _ => X.along_paid _ _ V),h0,hr⟩

namespace Trace
variable (tr : X.Trace Y k)
include tr

theorem path_model (path : X.PathModel p out ori) : Y.PathModel p out ori := by
  obtain ⟨q,act,rfl⟩ := tr.as_refresh
  exact path.refresh act

theorem path_refs (path : X.PathModel p out ori) (seed : X.PathStart p out ori) :
    Y.PathRefs p out ori := by
  induction tr with
  | start => exact seed.refs
  | @extend Z i d t prev pos seg ih =>
    have view := prev.path_model path
    refine seg.path_refs view ?_ _ seg.positive.le le_rfl
    by_cases zero : i = 0
    · exact (prev.zero zero).symm ▸ seed
    exact ih.start (pos zero p view.mark)

theorem path_flex (path : X.PathModel p out ori) (seed : X.PathStart p out ori)
    (pos : 0 < Y.p p) : Y.PathFlex p out ori :=
  (tr.path_model path).flex (tr.path_refs path seed) pos

theorem path_below (path : X.PathModel p out ori) (seed : X.PathStart p out ori)
    (l : Fin (h+1)) (below : l ≠ Fin.last h) :
    PathTurn (D p.1) (Y.paid p.1) (Y.B.f p.1) out ori l :=
  ((tr.path_model path).views l).some.reversible (tr.path_model path)
    (tr.path_refs path seed) (.inr below)

end Trace
end TriangleFree.Search.Position
