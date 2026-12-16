-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ExposeReverse
public import TriangleFree.LiveSegment

@[expose] public section

/-!
Expose all real visits of the most recent contraction, retaining the
charges of its children. The one-layer score keeps the current
adjustments on the projected output. The reference at each zero mark
may depend on that mark.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
noncomputable section

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) (T : X.L.Round k) (Y : Position W D K)

def layer (q : Port n m → ℝ) (v : Fin n) : Word m → ℝ :=
  ParitySites.paidAt (T.sites X.A v) (shift X.G (X.p - Y.p) v) (fun i => q (v,i))

def References (q : Port n m → ℝ) : Prop :=
  ∀ v, ∀ s ∈ T.sites X.A v, ∃ U, MaxWord (X.S v) (X.layer T Y q v) U ∧
    T.proj X.A v U s.i = false ∧ Turn (X.S v) (X.layer T Y q v) U s.i s.j

namespace Step
variable {X T Y} {r : Port n m} (step : X.Step T Y r)
  {q q' : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}
  {v : Fin n} {U : Word m} {s : ParitySite m}
include step

theorem layer_fiber (q : Port n m → ℝ) (v : Fin n) :
    FiberMax (X.S v) (X.layer T Y q v) (T.proj X.A v) (shift Y.G q v) := by
  rw [step.stored]
  have h := T.fiber X.A X.S (shift X.G (X.p - Y.p)) v
  constructor
  · intro U hu
    exact add_le_add_left (h.bound U hu) _
  intro V hv
  obtain ⟨U,hu,rfl,e⟩ := h.attained V hv
  exact ⟨U,hu,rfl,congrArg (fun z => z + priceScore q v (T.proj X.A v U)) e⟩

theorem layer_top (top : MaxWord (X.S v) (X.layer T Y q v) U) :
    MaxWord (Y.S v) (shift Y.G q v) (T.proj X.A v U) := by
  rw [step.domain]
  exact ((step.layer_fiber q v).tight top).1

theorem layer_lift (top : MaxWord (Y.S v) (shift Y.G q v) U) :
    ∃ B, MaxWord (X.S v) (X.layer T Y q v) B ∧ T.proj X.A v B = U ∧
      X.layer T Y q v B = shift Y.G q v U := by
  rw [step.domain] at top
  exact (step.layer_fiber q v).lift top

/-- Attainment within a projection fiber is independent of every active price. -/
theorem layer_carry (peak : MaxWord (X.S v) (X.layer T Y q v) U)
    (keep : MaxWord (Y.S v) (shift Y.G q' v) (T.proj X.A v U)) :
    MaxWord (X.S v) (X.layer T Y q' v) U := by
  obtain ⟨V,best,eq,_⟩ := step.layer_lift keep
  have h := peak.2 _ best.1
  change shift X.G (X.p - Y.p) v V + priceScore q v (T.proj X.A v V) ≤
    shift X.G (X.p - Y.p) v U + priceScore q v (T.proj X.A v U) at h
  rw [eq] at h
  refine ⟨peak.1,fun Z hz => (best.2 Z hz).trans ?_⟩
  change shift X.G (X.p - Y.p) v V + priceScore q' v (T.proj X.A v V) ≤
    shift X.G (X.p - Y.p) v U + priceScore q' v (T.proj X.A v U)
  rw [eq]
  exact add_le_add_left (le_of_add_le_add_right h) _

theorem layer_start : X.layer T Y Y.p = X.current := by
  funext v Z
  change shift X.G (X.p - Y.p) v Z + priceScore Y.p v (T.proj X.A v Z) = _
  rw [T.price_outside X.A Y.p step.prices.hidden]
  change shift (shift X.G (X.p - Y.p)) Y.p v Z = _
  rw [shift_add,sub_add_cancel]
  rfl

theorem fresh_group : T.fresh ∈ Y.L.groups := by
  rw [step.layout]
  exact (T.mem_next step.pos).mpr (.inl rfl)

theorem site_mark (hs : s ∈ T.sites X.A v) : Y.L.marked (v,s.i) := by
  obtain ⟨_,hl,_⟩ := T.mem_sites X.A hs
  exact ⟨_,step.fresh_group,T.fresh_of_left hl⟩

theorem base_turn (hs : s ∈ T.sites X.A v) :
    Turn (X.S v) (X.layer T Y Y.p v) (X.A v) s.i s.j := by
  obtain ⟨i,hl,hr,_⟩ := T.mem_sites X.A hs
  have turn := step.allowed.turns i
  rw [hl,hr] at turn
  rw [step.layer_start]
  exact (show Link X.S X.current X.A (v,s.i) (v,s.j) from turn).2

theorem base_off (hs : s ∈ T.sites X.A v) : T.proj X.A v (X.A v) s.i = false := by
  obtain ⟨_,hl,_⟩ := T.mem_sites X.A hs
  have h := step.zero _ (T.fresh_of_left hl)
  rw [step.assignment] at h
  exact h

theorem references_start : X.References T Y Y.p := by
  intro v s hs
  exact ⟨_,by rw [step.layer_start]; exact X.now.peak v,step.base_off hs,step.base_turn hs⟩

/-- While the charge is positive every exposed lift of every zero
output can be reversed with all other arguments fixed. -/
theorem layer_turn (act : Active Y.L Y.S Y.G q A c)
    (refs : X.References T Y q) (hs : s ∈ T.sites X.A v) (pos : 0 < q (v,s.i))
    (top : MaxWord (X.S v) (X.layer T Y q v) U)
    (zero : T.proj X.A v U s.i = false) :
    Turn (X.S v) (X.layer T Y q v) U s.i s.j := by
  obtain ⟨R,best,off,turn⟩ := refs _ _ hs
  have pair := T.sites_pairwise X.A v
  have opposite : ∃ V, MaxWord (X.S v) (X.layer T Y q v) V ∧
      T.proj X.A v V s.i = false ∧ U s.i ≠ V s.i := by
    by_cases e : U s.i = R s.i
    · exact ⟨_,turn.2,by rw [Layout.Round.proj,ParitySites.flip_at pair hs]; exact off,
        by simp [flip,e]⟩
    exact ⟨_,best,off,e⟩
  obtain ⟨V,hV,zV,ne⟩ := opposite
  have fresh (t) (ht : t ∈ T.sites X.A v) : (v,t.i) ∈ T.fresh := by
    obtain ⟨_,hl,_⟩ := T.mem_sites X.A ht
    exact T.fresh_of_left hl
  have same := (Y.L.legal_iff.mp act.funds.legal).1 _ step.fresh_group
  refine ParitySites.reverse_at pair hs (shift_exchange X.B.exchange _ v)
    (fun t ht => same _ (fresh t ht) _ (fresh _ hs)) pos top hV zero zV ne ?_
  intro t ht diff on Z hZ eq
  have reg := (Y.refresh act).regular
  refine reg.no_transfer act.peak step.fresh_group (fresh _ hs) (fresh _ ht)
    (step.layer_top top) zero on ⟨diff,?_⟩
  rw [Layout.Round.proj,← eq]
  exact step.layer_top hZ

end Step
end
end TriangleFree.Search.Position
