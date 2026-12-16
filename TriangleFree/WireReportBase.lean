-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireAssembly
public import TriangleFree.WireTreePoint

@[expose] public section

/-! Payment of a whole reported word. The report in the gain field can
be any feasible legal record, including one completed at a single gate.
Stability relates each transfer to the common record. -/
namespace TriangleFree.Wiring.Panel.Layout
open Graph Finset
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k}
    {D : Panel n} {w : Vec m} {L : D.Layout H w} {Z : D.State}
    {M : Word k} {edge : Fin m → Fin k}
    {transfer : D.I → D.I → Transcript n k → ℚ}

structure Bills (L : D.Layout H w) (Z : D.State) (G : Graph n k)
    (M : Word k) (edge : Fin m → Fin k) (transfer : D.I → D.I → Transcript n k → ℚ)
    (load : Word m → Fin n → ℚ) : Prop where
  cancel : ∀ i j x, transfer i j x = -transfer j i x
  stable : ∀ z, G.Admissible M z → ∀ i j x,
    G.Completed M (L.B i) (L.C i) x z → transfer i j x = transfer i j z
  gain : ∀ x, G.starOK x → G.Feasible (reported x) →
    ∃ Y : D.State, D.Valid Y ∧ (∀ v, D.load Y v = load (reported x ∘ edge) v) ∧
      ∀ i, (∑ e, L.coeff i e * (bit (reported x (edge e)) - bit (M (edge e)))) +
        (∑ j, transfer i j x) ≤ (D.cell i).F (Y i) - (D.cell i).F (Z i)

theorem Bills.reverse {load : Word m → Fin n → ℚ} (h : L.Bills Z G M edge transfer load)
    (z : Transcript n k) (ok : G.Admissible M z) (i j : D.I) (x y : Transcript n k)
    (left : G.Completed M (L.B i) (L.C i) x z) (right : G.Completed M (L.B j) (L.C j) y z) :
    transfer i j x = -transfer j i y := by
  rw [h.stable z ok i j x left,h.stable z ok j i y right,h.cancel i j z]

abbrev Report (L : D.Layout H w) (Z : D.State) (G : Graph n k) (M : Word k)
    (edge : Fin m → Fin k) (transfer : D.I → D.I → Transcript n k → ℚ) : Prop :=
  L.Bills Z G M edge transfer H.degree

theorem Report.at_chart (h : L.Report Z G M edge transfer) {i : D.I} {x z : Transcript n k}
    (c : G.Completed M (L.B i) (L.C i) x z) :
    ∃ Y ∈ (D.cell i).S, (∑ e, L.coeff i e * (bit (reported x (edge e)) - bit (M (edge e)))) +
      (∑ j, transfer i j x) ≤ (D.cell i).F Y - (D.cell i).F (Z i) := by
  obtain ⟨Y,valid,_,gain⟩ := h.gain x c.legal c.feasible
  exact ⟨Y i,valid.1 i,gain i⟩

theorem Report.sum_zero (h : L.Report Z G M edge transfer) (x : Transcript n k) :
    (∑ i, ∑ j, transfer i j x) = 0 := by
  have eq : (∑ i, ∑ j, transfer i j x) = -(∑ i, ∑ j, transfer i j x) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h.cancel _ _ _
  linarith only [eq]

theorem extend_delta {p : ℕ} {inc : Fin p → Fin m} (inj : Function.Injective inc)
    (q : Vec p) (edge : Fin m → Fin k) (M X : Word k) :
    (∑ j, Function.extend inc q (fun _ => 0) j * (bit (X (edge j)) - bit (M (edge j)))) =
      ∑ i, q i * (bit (X ((edge ∘ inc) i)) - bit (M ((edge ∘ inc) i))) := by
  rw [← sum_subset (subset_univ (univ.image inc)) (fun j _ miss => ?_),sum_image inj.injOn]
  · simp only [inj.extend_apply,Function.comp_apply]
  have no : ¬∃ i, inc i = j := by
    rintro ⟨i,rfl⟩
    exact miss (mem_image_of_mem inc (mem_univ i))
  rw [Function.extend_apply' _ _ _ no,zero_mul]

end TriangleFree.Wiring.Panel.Layout
