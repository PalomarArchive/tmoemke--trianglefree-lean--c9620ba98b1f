-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBase
public import TriangleFree.CertRigid

@[expose] public section

/-!
Attainment and one-site rigidity at a certified cut. Working at frozen
prices removes any need for a common maximizing reference assignment
at an intermediate cut. A different original lift may be used at
every gate.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Cut W D K) {U V : Assignment n m}

def Attains (U : Assignment n m) : Prop :=
  accepts D U ∧ ∀ v, priced K X.H X.B.π X.B.fee v (U v) = X.G v (X.B.project U v)

theorem attains_of_peak
    (peak : ∀ v, MaxWord (D v) (priced K X.H X.payment.π X.payment.fee v) (U v)) :
    X.Attains U := by
  refine ⟨fun v => (peak v).1,fun v => ?_⟩
  have eq := ((X.payment.fiber v).tight (peak v)).2.symm
  rw [X.payment.full,shift] at eq
  exact add_right_cancel eq

variable {X} {Y Z : Cut W D K} {T : X.L.Round k} {r : Port n m}

theorem Attains.mem (hu : X.Attains U) : accepts X.S (X.B.project U) := by
  intro v
  rw [X.B.dom]
  exact Finset.mem_image_of_mem _ (hu.1 v)

namespace Step
variable (step : X.Step T Y r)
include step

theorem projection (U : Assignment n m) : T.project X.A (X.B.project U) = Y.B.project U := by
  unfold Stored.project
  rw [step.sites]
  rfl

theorem pull_frozen (hu : Y.Attains U) :
    X.Attains U ∧ ∀ v, shift X.G (X.p - Y.p) v (X.B.project U v) = Y.G v (Y.B.project U v) := by
  have mem : accepts X.S (X.B.project U) := by
    intro v
    rw [X.B.dom]
    exact Finset.mem_image_of_mem _ (hu.1 v)
  have both (v) : priced K X.H X.B.π X.B.fee v (U v) = X.G v (X.B.project U v) ∧
      shift X.G (X.p - Y.p) v (X.B.project U v) = Y.G v (Y.B.project U v) := by
    have low := (X.B.fiber v).bound _ (hu.1 v)
    have high : shift X.G (X.p - Y.p) v (X.B.project U v) ≤ Y.G v (Y.B.project U v) := by
      rw [step.stored v _ (hu.mem v),← step.projection]
      exact (T.fiber X.A X.S (shift X.G (X.p-Y.p)) v).bound _ (mem v)
    have e := hu.2 v
    rw [step.raw] at e
    have tight : shift X.G (X.p - Y.p) v (X.B.project U v) = Y.G v (Y.B.project U v) :=
      le_antisymm high (e.symm.trans_le (add_le_add_left low _))
    exact ⟨add_right_cancel (e.trans tight.symm),tight⟩
  exact ⟨⟨hu.1,fun v => (both v).1⟩,fun v => (both v).2⟩

theorem pull (hu : Y.Attains U) :
    X.Attains U ∧ ∀ v, X.current v (X.B.project U v) = Y.current v (Y.B.project U v) := by
  obtain ⟨old,eq⟩ := step.pull_frozen hu
  refine ⟨old,fun v => ?_⟩
  change shift X.G X.p v (X.B.project U v) = Y.G v (Y.B.project U v) +
      priceScore Y.p v (Y.B.project U v)
  rw [← eq v,← step.projection,Layout.Round.project,
    T.price_outside X.A Y.p step.prices.hidden]
  change shift X.G X.p v (X.B.project U v) =
    shift (shift X.G (X.p-Y.p)) Y.p v (X.B.project U v)
  rw [shift_add,sub_add_cancel]

end Step

theorem Stack.pull {i} (h : Stack Y Z i) (hu : Z.Attains U) : Y.Attains U := by
  induction h with
  | start => exact hu
  | move _ _ ih => exact ih hu
  | push _ step ih => exact ih (step.pull hu).1

/-- Only the outputs of this one gate need to coincide. Other gates,
and even the terminal maximizing assignments, may be different. -/
theorem Step.rigid (step : X.Step T Y r) {i : ℕ} (path : Stack Y Z i)
    (hu : Z.Attains U) (hv : Z.Attains V) (w : Fin n)
    (same : Y.B.project U w = Y.B.project V w)
    {j : Fin k} {a b : Fin m}
    (l : T.C.left j = .inl (w,a)) (h : T.C.right j = .inl (w,b))
    (one : Y.B.project U w a = true)
    (single : ∀ t, t ≠ j → ∀ e, T.C.left t = .inl (w,e) → Y.B.project U w e = false) :
    X.B.project U w a = X.B.project V w a ∧ X.B.project U w b = X.B.project V w b := by
  obtain ⟨u,eu⟩ := step.pull_frozen (path.pull hu)
  obtain ⟨s,es⟩ := step.pull_frozen (path.pull hv)
  refine T.gate_rigid_certified step.allowed.gate step.allowed.last step.allowed.certified
    (X.B.upper step.prices.old.legal) u.mem s.mem w ?_ ?_ l h ?_ ?_
  · rw [step.projection,step.projection,same]
  · rw [eu,es,same]
  · rw [step.projection]
    exact one
  rw [step.projection]
  exact single

namespace Step
variable (step : X.Step T Y r) {v : Fin n} {s : ParitySite m}
include step

theorem fresh_group : T.fresh ∈ Y.L.groups := by
  rw [step.layout]
  exact (T.mem_next step.pos).mpr (.inl rfl)

theorem site_mark (hs : s ∈ T.sites X.A v) : Y.L.marked (v,s.i) := by
  obtain ⟨_,hl,_⟩ := T.mem_sites X.A hs
  exact ⟨_,step.fresh_group,T.fresh_of_left hl⟩

theorem untouched_group {g : Finset (Port n m)} (hg : g ∈ T.untouched) :
    g ∈ Y.L.groups := by
  rw [step.layout]
  exact (T.mem_next step.pos).mpr (.inr hg)

theorem old_mark_outside {p : Port n m} (hp : X.L.marked p) (away : T.away p) :
    Y.L.marked p := by
  obtain ⟨g,hg,mem⟩ := hp
  by_cases kept : ∀ i, T.visit i ≠ some g
  · exact ⟨_,step.untouched_group (T.mem_untouched.mpr ⟨hg,kept⟩),mem⟩
  obtain ⟨i,hi⟩ := not_forall.mp kept
  refine ⟨_,step.fresh_group,T.mem_fresh.mpr ⟨i,?_⟩⟩
  rw [T.group_center (not_not.mp hi)]
  exact Finset.mem_filter.mpr ⟨mem,away⟩

theorem meets_trace {v : Fin n} {a : Fin m} (onTrace : ¬T.away (v,a)) :
    ∃ (i : Fin k) (u w : Fin m), T.C.left i = .inl (v,u) ∧
      T.C.right i = .inl (v,w) ∧ (a = u ∨ a = w) := by
  unfold Layout.Round.away Layout.Round.off at onTrace
  push Not at onTrace
  obtain ⟨i,hi⟩ := onTrace
  cases t : T.visit i with
  | none =>
    obtain ⟨⟨x,u⟩,⟨y,w⟩,hl,hr⟩ := T.real i t
    have eq : x = y := step.allowed.gate i _ _ hl hr
    subst y
    have pair : ((v,a) = (x,u) ∨ (v,a) = (x,w)) := by
      by_cases h : Sum.inl (v,a) = T.C.left i
      · exact .inl (Sum.inl.inj (h.trans hl))
      exact .inr (Sum.inl.inj ((hi h).trans hr))
    obtain rfl : v = x := pair.elim (congrArg Prod.fst) (congrArg Prod.fst)
    exact ⟨i,u,w,hl,hr,pair.imp (congrArg Prod.snd) (congrArg Prod.snd)⟩
  | some g =>
    obtain ⟨_,_,_,_,_,hl,hr⟩ := T.center i _ t
    simp [hl,hr] at hi

omit step in
theorem site_of_visit {v : Fin n} {i j : Fin m} {a : Fin k}
    (hl : T.C.left a = .inl (v,i)) (hr : T.C.right a = .inl (v,j)) :
    ∃ s ∈ T.sites X.A v, s.i = i ∧ s.j = j := by
  let t : T.AtVisit v := ⟨a,(i,j),hl,hr⟩
  obtain ⟨l,h⟩ := T.coords X.A v t
  exact ⟨T.site X.A v t,List.mem_map.mpr ⟨t,by simp,rfl⟩,
    congrArg Prod.snd (Sum.inl.inj (l.symm.trans hl)),
    congrArg Prod.snd (Sum.inl.inj (h.symm.trans hr))⟩

theorem site_of_used {v : Fin n} {i : Fin m} (used : ¬T.away (v,i)) :
    ∃ s ∈ T.sites X.A v, i = s.i ∨ i = s.j := by
  obtain ⟨a,u,w,hl,hr,pair⟩ := step.meets_trace used
  obtain ⟨s,hs,rfl,rfl⟩ := site_of_visit (X := X) (T := T) hl hr
  exact ⟨s,hs,pair⟩

end Step
end TriangleFree.Search.Cut
