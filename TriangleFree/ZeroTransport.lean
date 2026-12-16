-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdvancePosition
public import TriangleFree.TurnsPath

@[expose] public section

/-!
Track maximizing zero witnesses on the original words. During a price
segment keeping the reference maximizing, a witness at just one interior
point suffices. Exchange makes this equivalent to a neutral turn at the
start whenever the reference selects the mark.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {Y : Position W D K}

noncomputable def paid := priced K X.H X.payment.π X.payment.fee

def Witnessed : Prop := ∀ p : Port n m, X.L.marked p →
  ∃ U, MaxWord (D p.1) (X.paid p.1) U ∧ X.B.f p.1 U p.2 = false

theorem witnessed_of_zero (h : ∀ p : Port n m, X.L.marked p →
    ∃ U, MaxWord (X.S p.1) (X.current p.1) U ∧ U p.2 = false) : X.Witnessed := by
  intro p hp
  obtain ⟨U,peak,zero⟩ := h p hp
  rw [X.B.dom] at peak
  obtain ⟨V,top,eq,_⟩ := (X.payment.fiber p.1).lift peak
  exact ⟨V,top,by rw [eq,zero]⟩

namespace Step
variable {X} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
include step

theorem same_score : Y.paid = X.paid := by
  funext v U
  rw [paid,paid,Y.payment.full,X.payment.full,step.raw,step.sites]
  change _ + priceScore Y.p v (T.proj X.A v (X.B.f v U)) = _
  rw [T.price_outside X.A Y.p step.prices.hidden]
  simp only [priceScore,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  abel

theorem witnessed (old : X.Witnessed) : Y.Witnessed := by
  intro p mark
  by_cases fresh : p ∈ T.fresh
  · have top := Y.now.peak p.1
    have mem : MaxWord ((D p.1).image (Y.B.f p.1)) (Y.current p.1) (Y.A p.1) := by
      rw [← Y.B.dom]
      exact top
    obtain ⟨V,best,eq,_⟩ := (Y.payment.fiber p.1).lift mem
    exact ⟨V,best,by rw [eq,step.zero p fresh]⟩
  rw [step.layout] at mark
  obtain ⟨g,hg,hp⟩ := mark
  have keep := ((T.mem_next step.pos).mp hg).resolve_left (fun e => fresh (e ▸ hp))
  obtain ⟨V,best,eq⟩ := old p ⟨g,(T.mem_untouched.mp keep).1,hp⟩
  refine ⟨V,by rw [step.same_score]; exact best,?_⟩
  rw [step.sites]
  exact (T.project_outside X.A (fun v => X.B.f v V) p (T.untouched_away keep hp)).trans eq

end Step

noncomputable def slope (q : Port n m → ℝ) (v : Fin n) : Prices ℝ m :=
  fun i => q (v,i) - X.p (v,i)

theorem motion_end (q : Port n m → ℝ) (v : Fin n) :
    motion (X.current v) (X.slope q v) 1 = shift X.G q v := by
  funext U
  simp only [motion,current,shift,pay,slope,one_mul,priceScore,sub_mul,Finset.sum_sub_distrib,
    asScalar,indicator]
  abel

variable {q : Port n m → ℝ} {c : Port n m → Bool}
    (act : Active X.L X.S X.G q X.A c)

theorem price_change (v : Fin n) (U : Word m) :
    (X.refresh act).paid v U = X.paid v U + 1 * pay (X.slope q v) (X.B.f v U) := by
  rw [paid,paid,(X.refresh act).payment.full,X.payment.full]
  simp only [refresh,pay,slope,one_mul,priceScore,sub_mul,Finset.sum_sub_distrib,asScalar,indicator]
  abel

def NeutralAt (q : Port n m → ℝ) (p : Port n m) : Prop :=
  X.A p.1 p.2 = true → ∃ j, Turn (X.S p.1) (X.current p.1) (X.A p.1) p.2 j ∧
    TriangleFree.rate (X.slope q p.1) (X.A p.1) p.2 +
      TriangleFree.rate (X.slope q p.1) (X.A p.1) j = 0

include act in
theorem interior_iff (p : Port n m) {s : ℝ} (pos : 0 < s) (lt : s < 1) :
    (∃ V, MaxWord (X.S p.1) (motion (X.current p.1) (X.slope q p.1) s) V ∧ V p.2 = false) ↔
      X.NeutralAt q p := by
  have hx := X.now.peak p.1
  have ht := act.peak p.1
  rw [← X.motion_end] at ht
  have hs := max_motion_segment hx ht pos.le lt.le
  constructor
  · rintro ⟨V,best,off⟩ on
    obtain ⟨j,_,t,_⟩ := tight_exchange (exchange_motion (X.exchange p.1) _ _) hs best
      (show X.A p.1 p.2 ≠ V p.2 by simp [on,off])
    obtain ⟨old,eq⟩ := (max_motion_interior hx ht pos lt _).mp t.2
    exact ⟨j,⟨t.1,old⟩,(value_flip _ _ t.1).symm.trans (sub_eq_zero.mpr eq)⟩
  intro neutral
  exact zero_witness hx neutral hs

theorem common_zero (p : Port n m) (neutral : X.NeutralAt q p) :
    ∃ U, MaxWord (D p.1) (X.paid p.1) U ∧ MaxWord (D p.1) ((X.refresh act).paid p.1) U ∧
      X.B.f p.1 U p.2 = false := by
  have hx := X.now.peak p.1
  have ht := act.peak p.1
  rw [← X.motion_end] at ht
  unfold NeutralAt at neutral
  rw [X.B.dom] at hx ht neutral
  exact surviving_zero (X.payment.fiber p.1) (fun U _ => X.price_change act p.1 U) hx ht neutral

end TriangleFree.Search.Position
