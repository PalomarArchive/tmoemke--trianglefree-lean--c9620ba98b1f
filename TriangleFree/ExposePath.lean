-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ExposeLayer

@[expose] public section

/-!
Arbitrary finite sequences of actual price segments after an insertion.
The initial motion keeps the projected insertion word. Later segments
can change that word and the center selections at each event. No
lower bound on a positive charge or on a segment length is needed.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (Y : Position W D K)

/-- Price paths at a fixed layout. A new search with different words
may start whenever all current charges are positive. -/
inductive LayerPath : (Port n m → ℝ) → Prop
  | start : LayerPath Y.p
  | move {q A c d t} (path : LayerPath q) (act : Active Y.L Y.S Y.G q A c)
      (can : (Y.refresh act).Positive ∨ (q = Y.p ∧ A = Y.A))
      (seg : (Y.refresh act).LiveSegment d t)
      (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) : LayerPath ((Y.refresh act).along d u)

namespace Step
variable {Y} {X : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
  {q q' d : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}
  {t : ℝ} {v : Fin n} {U : Word m} {s : ParitySite m}
include step

theorem carry_turn (hs : s ∈ T.sites X.A v) (peak : MaxWord (X.S v) (X.layer T Y q v) U)
    (turn : Turn (X.S v) (X.layer T Y q v) U s.i s.j)
    (keep : MaxWord (Y.S v) (shift Y.G q' v) (T.proj X.A v U)) :
    MaxWord (X.S v) (X.layer T Y q' v) U ∧
      Turn (X.S v) (X.layer T Y q' v) U s.i s.j := by
  refine ⟨step.layer_carry peak keep,turn.1,step.layer_carry turn.2 ?_⟩
  rw [Layout.Round.proj,ParitySites.flip_at (T.sites_pairwise X.A v) hs]
  exact keep

theorem references_move (refs : X.References T Y q)
    (act : Active Y.L Y.S Y.G q A c)
    (can : (Y.refresh act).Positive ∨ (q = Y.p ∧ A = Y.A))
    (seg : (Y.refresh act).LiveSegment d t)
    (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) : X.References T Y ((Y.refresh act).along d u) := by
  let Z := Y.refresh act
  intro v s hs
  rcases can with pos | ⟨eq,eq'⟩
  · have marked := step.site_mark hs
    obtain ⟨V,hV,off,keep⟩ := seg.common (v,s.i) marked
    have old : MaxWord (Y.S v) (shift Y.G q v) (Y.B.f v V) := by
      rw [Y.B.dom]
      exact ((Z.payment.fiber v).tight hV).1
    have new : MaxWord (Y.S v) (shift Y.G (Z.along d u) v) (Y.B.f v V) := by
      rw [Y.B.dom]
      exact (((Z.refresh (seg.keep u hu hut)).payment.fiber v).tight (keep u hu hut)).1
    obtain ⟨B,hB,e,_⟩ := step.layer_lift old
    have zero : T.proj X.A v B s.i = false := by rw [e]; exact off
    have turn := step.layer_turn act refs hs (pos _ marked) hB zero
    obtain ⟨best,rev⟩ := step.carry_turn hs hB turn (q' := Z.along d u) (by rw [e]; exact new)
    exact ⟨_,best,zero,rev⟩
  have keep : MaxWord (Y.S v) (shift Y.G (Z.along d u) v) (T.proj X.A v (X.A v)) := by
    have he : T.proj X.A v (X.A v) = A v := by rw [eq',step.assignment]; rfl
    rw [he]
    exact (seg.keep u hu hut).peak v
  have peak : MaxWord (X.S v) (X.layer T Y Y.p v) (X.A v) := by
    rw [step.layer_start]
    exact X.now.peak v
  obtain ⟨best,rev⟩ := step.carry_turn hs peak (step.base_turn hs) keep
  exact ⟨_,best,step.base_off hs,rev⟩

theorem references_path (path : Y.LayerPath q) : X.References T Y q := by
  induction path with
  | start => exact step.references_start
  | move _ act can seg u hu hut ih => exact step.references_move ih act can seg u hu hut

/-- At the end of the last segment, every reversible site of the
prescribed interior word remains reversible. This conclusion need
not hold for words first becoming maximizing at zero charge. -/
theorem endpoint_turn (path : Y.LayerPath q)
    (act : Active Y.L Y.S Y.G q A c)
    (can : (Y.refresh act).Positive ∨ (q = Y.p ∧ A = Y.A))
    (seg : (Y.refresh act).LiveSegment d t)
    (hs : s ∈ T.sites X.A v) (u : ℝ) (hu : 0 < u) (hut : u < t)
    (top : MaxWord (X.S v) (X.layer T Y ((Y.refresh act).along d u) v) U)
    (off : T.proj X.A v U s.i = false) :
    MaxWord (X.S v) (X.layer T Y ((Y.refresh act).along d t) v) U ∧
      Turn (X.S v) (X.layer T Y ((Y.refresh act).along d t) v) U s.i s.j := by
  have refs := step.references_path (.move path act can seg u hu.le hut.le)
  have turn := step.layer_turn (seg.keep u hu.le hut.le) refs hs
    (seg.interior u hu hut _ (step.site_mark hs)) top off
  have h := step.layer_top top
  obtain ⟨peak,eq⟩ := (seg.interval v _ u hu hut).mp h
  have tight := (seg.keep t seg.positive.le le_rfl).peak v
  rw [(Y.refresh act).along_current] at tight
  have last := neutral_tight ((Y.refresh act).now.peak v) peak eq tight
  change MaxWord _ (motion ((Y.refresh act).current v) (fun i => d (v,i)) t) _ at last
  rw [← (Y.refresh act).along_current] at last
  exact step.carry_turn hs top turn last

end Step
end TriangleFree.Search.Position
