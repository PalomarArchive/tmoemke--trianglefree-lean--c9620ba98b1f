-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ZeroTransport
public import TriangleFree.Slack

@[expose] public section

/-!
An admissible price direction descends at unit speed even when the
stored system contains hidden charges. The derivative of each live
row is counted at its selected mark, independently of agreement.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {d : Port n m → ℝ} {t : ℝ}

structure Direction (d : Port n m → ℝ) : Prop where
  legal : X.L.Legal d
  start : ∀ p, X.L.marked p → X.p p = 0 → 0 < d p
  safe : ∀ v i j, Turn (X.S v) (X.current v) (X.A v) i j →
    rate (fun k => d (v,k)) (X.A v) i + rate (fun k => d (v,k)) (X.A v) j ≤ 0
  neutral : ∀ p : Port n m, X.L.marked p → X.A p.1 p.2 = true →
    ∃ j, Turn (X.S p.1) (X.current p.1) (X.A p.1) p.2 j ∧
      rate (fun k => d (p.1,k)) (X.A p.1) p.2 + rate (fun k => d (p.1,k)) (X.A p.1) j = 0
  slope : (∑ v, pay (fun i => d (v,i)) (X.A v)) -
    (∑ g ∈ X.L.groups, ∑ p ∈ g, d p * asScalar (X.c p)) = -1

def along (d : Port n m → ℝ) (t : ℝ) : Port n m → ℝ := fun p => X.p p + t * d p

theorem along_legal (dir : X.Direction d) (t : ℝ) : X.L.Legal (X.along d t) := by
  obtain ⟨eq,anti⟩ := X.L.legal_iff.mp dir.legal
  obtain ⟨old,skew⟩ := X.L.legal_iff.mp X.now.funds.legal
  apply X.L.legal_of_constant
  · intro g hg a ha b hb
    rw [along,along,eq g hg a ha b hb,old g hg a ha b hb]
  intro a off
  rw [along,along,anti a off,skew a off]
  ring

theorem along_current (d : Port n m → ℝ) (t : ℝ) (v : Fin n) :
    shift X.G (X.along d t) v = motion (X.current v) (fun i => d (v,i)) t := by
  funext U
  simp only [shift,along,current,motion,pay,priceScore,add_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.mul_sum,asScalar,indicator]
  abel

theorem along_paid (act : Active X.L X.S X.G (X.along d t) X.A X.c) (v : Fin n) (U : Word m) :
    (X.refresh act).paid v U = X.paid v U + t * pay (fun i => d (v,i)) (X.B.f v U) := by
  rw [paid,paid,(X.refresh act).payment.full,X.payment.full]
  simp only [refresh,along,pay,priceScore,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum,
    asScalar,indicator]
  abel

theorem live_rows_injective :
    Set.InjOn (fun g : Finset (Port n m) => g.image X.B.frame.lab) ↑X.L.groups := by
  intro g hg j hj eq
  by_contra ne
  obtain ⟨a,ha⟩ := X.L.present g hg
  have mem := Finset.mem_image_of_mem X.B.frame.lab ha
  change g.image X.B.frame.lab = j.image X.B.frame.lab at eq
  rw [eq] at mem
  obtain ⟨b,hb,h⟩ := Finset.mem_image.mp mem
  have e := X.B.frame.inj b a (X.L.live_mark hj hb) (X.L.live_mark hg ha) h
  exact Finset.disjoint_left.mp (X.L.apart g hg j hj ne) ha (e ▸ hb)

theorem along_fees (act : Active X.L X.S X.G (X.along d t) X.A X.c) :
    (∑ r ∈ X.H, (X.refresh act).payment.fee r) - (∑ r ∈ X.H, X.payment.fee r) =
      t * ∑ g ∈ X.L.groups, ∑ p ∈ g, d p * asScalar (X.c p) := by
  classical
  let row (g : Finset (Port n m)) := g.image X.B.frame.lab
  have sub : X.L.groups.image row ⊆ X.H := by
    intro r hr
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
    exact X.B.frame.old g hg
  rw [← Finset.sum_sub_distrib,← Finset.sum_subset sub,Finset.sum_image X.live_rows_injective,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨a,⟨ha,yes⟩,unique⟩ := X.now.single g hg
    have e : (X.refresh act).payment.fee (row g) = X.along d t a :=
      (X.refresh act).payment.live g hg a ha
    rw [e,show X.payment.fee (row g) = X.p a from X.payment.live g hg a ha,
      Finset.sum_eq_single_of_mem a ha]
    · simp [along,yes,asScalar]
    intro b hb ne
    have no : X.c b ≠ true := fun h => ne (unique b ⟨hb,h⟩)
    simp [asScalar,no]
  intro r hr off
  have still (g) (hg : g ∈ X.L.groups) : g.image X.B.frame.lab ≠ r :=
    fun e => off (Finset.mem_image.mpr ⟨g,hg,e⟩)
  exact sub_eq_zero.mpr (((X.refresh act).payment.fixed r hr still).trans
    (X.payment.fixed r hr still).symm)

theorem along_descent (dir : X.Direction d)
    (act : Active X.L X.S X.G (X.along d t) X.A X.c) :
    (X.refresh act).value = X.value - t := by
  have gates : eval X.A (shift X.G (X.along d t)) =
      eval X.A X.current + t * ∑ v, pay (fun i => d (v,i)) (X.A v) := by
    simp only [eval,X.along_current,motion,Finset.sum_add_distrib,Finset.mul_sum]
  change eval X.A (shift X.G (X.along d t)) - (∑ r ∈ X.H, (X.refresh act).payment.fee r) = _
  rw [gates,value]
  have fees := X.along_fees act
  have slope := congrArg (fun z : ℝ => t*z) dir.slope
  linarith

theorem feasible_lower {Z : Assignment n m} (feas : Feasible W D Z) :
    eval Z K ≤ X.value := by
  rw [← sub_nonneg,X.slack feas]
  exact add_nonneg (Finset.sum_nonneg fun v _ => X.gate_nonneg feas v)
    (Finset.sum_nonneg (X.row_nonneg feas))

end
end TriangleFree.Search.Position
