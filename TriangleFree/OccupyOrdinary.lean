-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyOrdinaryBase

@[expose] public section

/-! Ordinary edge columns for a pair of independently chosen switches.
Agreement at deleted vertices suffices for individual multiplicities there. -/
namespace TriangleFree.Forest.Tag
open Graph Finset

theorem ordinary {n m : ℕ} (G : Graph n m) (T : Finset G.Page) (w : Vec m)
    (X Y : Word m) (r s : Vec n) (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2)
    (hx : G.Avoids T X) (hy : G.Avoids T Y)
    (lx : ∀ v, r v = 2 → G.degree X v = 0) (ly : ∀ v, s v = 2 → G.degree Y v = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → Vec n) (c : ι → ℚ),
      (∑ i, d i) = G.degree X - G.degree Y ∧
      (∀ i, Step (d i)) ∧ (∀ i, EvenStep (d i)) ∧
      (∀ v, r v = 2 → ∀ i, d i v ≤ 0) ∧ (∀ v, s v = 2 → ∀ i, 0 ≤ d i v) ∧
      ∀ D E : Finset ι, MatchAt r s d D E →
      ∃ A C, G.Avoids T A ∧ G.Avoids T C ∧
        G.degree A = G.degree X - ∑ i ∈ D, d i ∧
        G.degree C = G.degree Y + ∑ i ∈ E, d i ∧
        value w A = value w X - ∑ i ∈ D, c i ∧ value w C = value w Y + ∑ i ∈ E, c i ∧
        (∀ e, X e = false → Y e = false → A e = false ∧ C e = false) ∧
        ∀ e v, G.incidence v e = 1 → (r v = 2 ∨ s v = 2) →
          bit (A e) + bit (C e) = bit (X e) + bit (Y e) := by
  obtain ⟨B,h⟩ := G.packet_law T X Y a b hx hy
  let d := fun i : ↥B => ∑ e ∈ i.val, G.edgeShift X Y e
  let c := fun i : ↥B => ∑ e ∈ i.val, w e * (bit (X e) - bit (Y e))
  refine ⟨↥B,inferInstance,d,c,h.total,fun i => h.small _ i.property,h.even,?_,?_,?_⟩
  · intro v hv i
    unfold d
    rw [Finset.sum_apply]
    exact sum_nonpos fun e _ => mark_nonpos (lx v hv) Y e
  · intro v hv i
    unfold d
    rw [Finset.sum_apply]
    exact sum_nonneg fun e _ => mark_nonneg (ly v hv) X e
  intro D E agree
  refine ⟨_,_,(chosen_safe h D).1,(chosen_safe h E).2,?_,?_,?_,?_,?_,?_⟩
  · rw [degree_patch,chosen_sum h]
  · have opp : (∑ e ∈ E.biUnion Subtype.val, G.edgeShift Y X e) =
        -∑ e ∈ E.biUnion Subtype.val, G.edgeShift X Y e := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e _ => ?_
      funext v
      simp [edgeShift]
      ring
    rw [degree_patch,opp,chosen_sum h,sub_neg_eq_add]
  · rw [value_patch,chosen_sum h]
  · have opp : (∑ e ∈ E.biUnion Subtype.val, w e * (bit (Y e) - bit (X e))) =
        -∑ e ∈ E.biUnion Subtype.val, w e * (bit (X e) - bit (Y e)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun e _ => by ring
    rw [value_patch,opp,chosen_sum h,sub_neg_eq_add]
  · intro e he hf
    simp [patch,he,hf]
  · intro e v he hv
    by_cases same : X e = Y e
    · simp [patch,same]
    have mem : e ∈ B.biUnion id := by rw [h.cover]; exact mem_univ _
    obtain ⟨U,hu,eu⟩ := mem_biUnion.mp mem
    let i : ↥B := ⟨U,hu⟩
    have hi : e ∈ i.val := eu
    have nz : d i v ≠ 0 := marked_at_deleted hi he same (hv.imp (lx v) (ly v))
    have iff := agree v hv i nz
    by_cases sel : i ∈ D <;>
      simp only [patch,chosen_packet h D hi,chosen_packet h E hi,← iff,sel,
        ite_true,ite_false,add_comm]

end TriangleFree.Forest.Tag
