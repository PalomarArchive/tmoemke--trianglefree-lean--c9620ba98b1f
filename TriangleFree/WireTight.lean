-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireReport
public import TriangleFree.WireOptimum

@[expose] public section

namespace TriangleFree.Wiring.Panel.Layout
open Graph Finset
open scoped Classical
variable {n m : ℕ} {D : Panel n} {G : Graph n m} {M : Word m} {w : Vec m}
    {L : D.Layout G w} {Z : D.State} {t : D.I → D.I → Transcript n m → ℚ}

noncomputable def bill (L : D.Layout G w) (t : D.I → D.I → Transcript n m → ℚ)
    (M : Word m) (i : D.I) (x : Transcript n m) : ℚ :=
  (∑ e, L.coeff i e * (bit (reported x e) - bit (M e))) + ∑ j, t i j x

theorem Report.restrict (h : L.Report Z G M id t) {i : D.I} {x z : Transcript n m}
    (ok : G.Admissible M z) (read : G.Completed M (L.B i) (L.C i) x z) :
    L.bill t M i x = L.bill t M i z := by
  refine congrArg₂ (· + ·) (sum_congr rfl fun e _ => ?_)
    (sum_congr rfl fun j _ => h.stable z ok i j x read)
  by_cases zero : L.coeff i e = 0
  · rw [zero,zero_mul,zero_mul]
  have eq : reported x e = reported z e :=
    coeff_stable (H := G) (edge := id) (fun _ => rfl) ok read e zero
  rw [eq]

theorem Report.total (h : L.Report Z G M id t) (x : Transcript n m) :
    ∑ i, L.bill t M i x = value w (reported x) - value w M := by
  simp only [bill,sum_add_distrib,h.sum_zero,add_zero]
  rw [sum_comm]
  simp only [← sum_mul,L.total,mul_sub,sum_sub_distrib,value]

noncomputable def surplus (L : D.Layout G w) (t : D.I → D.I → Transcript n m → ℚ)
    (M : Word m) (Z Y : D.State) (i : D.I) (x : Transcript n m) : ℚ :=
  (D.cell i).F (Y i) - (D.cell i).F (Z i) - L.bill t M i x

/-- The gap to the supporting value is a single upper bound for the
sum of all nonnegative local surpluses. It is never spent per gate. -/
theorem Report.tight (h : L.Report Z G M id t)
    (ref : D.score Z = value w M)
    (best : ∀ Y, D.Valid Y → (∀ v, D.load Y v ≤ 2) → D.score Y ≤ value w M)
    {z : Transcript n m} (ok : G.Admissible M z) :
    ∃ Y : D.State, D.Valid Y ∧ (∀ v, D.load Y v = G.degree (reported z) v) ∧
      (∀ i, 0 ≤ L.surplus t M Z Y i z) ∧
      (∑ i, L.surplus t M Z Y i z) ≤ value w M - value w (reported z) ∧
      ∀ i x, G.Completed M (L.B i) (L.C i) x z →
        L.surplus t M Z Y i x = L.surplus t M Z Y i z ∧
        (value w (reported z) = value w M → L.bill t M i x = (D.cell i).F (Y i) - (D.cell i).F (Z i)) := by
  obtain ⟨Y,valid,loads,gain⟩ := h.gain z ok.legal ok.feasible
  have cap (v) : D.load Y v ≤ 2 := (loads v).le.trans (ok.feasible.1 v)
  have nn (i) : 0 ≤ L.surplus t M Z Y i z := sub_nonneg.mpr (gain i)
  have total : (∑ i, L.surplus t M Z Y i z) ≤ value w M - value w (reported z) := by
    simp only [surplus,sum_sub_distrib,h.total]
    change D.score Y - D.score Z - _ ≤ _
    linarith only [ref,best Y valid cap]
  refine ⟨Y,valid,loads,nn,total,fun i x read => ?_⟩
  have equal := h.restrict ok read
  refine ⟨by rw [surplus,surplus,equal],fun eq => ?_⟩
  have le := (single_le_sum (f := fun i => L.surplus t M Z Y i z)
    (fun j _ => nn j) (mem_univ i)).trans total
  rw [eq,sub_self] at le
  exact equal.trans (sub_eq_zero.mp (le_antisymm le (nn i))).symm

end TriangleFree.Wiring.Panel.Layout
