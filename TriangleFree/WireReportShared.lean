-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireReportBase

@[expose] public section

namespace TriangleFree.Wiring.Panel.Layout
open Graph Finset
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k}
    {D : Panel n} {w : Vec m} {L : D.Layout H w} {Z : D.State}
    {M : Word k} {edge : Fin m → Fin k}
    {transfer : D.I → D.I → Transcript n k → ℚ}

theorem coeff_stable (same : ∀ i, H.edge i = G.edge (edge i)) {z x : Transcript n k}
    (ok : G.Admissible M z) {i : D.I} (c : G.Completed M (L.B i) (L.C i) x z)
    (j : Fin m) (ne : L.coeff i j ≠ 0) : reported x (edge j) = reported z (edge j) := by
  have hit := L.cover i j ne
  rw [same] at hit
  have atEnd {u v : Fin n} (hu : u ∈ L.B i ∪ L.C i) (link : G.Links (edge j) u v) :
      reported x (edge j) = reported z (edge j) := by
    have mem : u ∈ G.centers M (reported x) (L.B i) (L.C i) := mem_union_left _ hu
    have done := c.closed u (G.in_region mem (mem_insert_self ..))
    simpa only [link.paint] using G.reported_paint_stable u c.inside ok.coherent ok.legal done v
  rcases hit with hu|hv
  · exact atEnd hu (G.links_edge _)
  exact atEnd hv (G.links_edge _).symm

/-- All restrictions of one admissible record are paid by the same
state of the open panel, with the entire degree vector of the record.
The state may depend on the common record. -/
theorem Report.common (h : L.Report Z G M edge transfer)
    (same : ∀ i, H.edge i = G.edge (edge i)) {z : Transcript n k} (ok : G.Admissible M z) :
    ∃ Y : D.State, D.Valid Y ∧ (∀ v, D.load Y v = H.degree (reported z ∘ edge) v) ∧
      ∀ i x, G.Completed M (L.B i) (L.C i) x z →
        (∑ e, L.coeff i e * (bit (reported x (edge e)) - bit (M (edge e)))) +
        (∑ j, transfer i j x) ≤ (D.cell i).F (Y i) - (D.cell i).F (Z i) := by
  obtain ⟨Y,valid,loads,gain⟩ := h.gain z ok.legal ok.feasible
  refine ⟨Y,valid,loads,fun i x c => ?_⟩
  apply le_of_eq_of_le _ (gain i)
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun e _ => ?_
    by_cases zero : L.coeff i e = 0
    · rw [zero,zero_mul,zero_mul]
    rw [coeff_stable same ok c e zero]
  exact sum_congr rfl fun j _ => h.stable z ok i j x c

end TriangleFree.Wiring.Panel.Layout
