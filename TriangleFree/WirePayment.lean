-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTight

@[expose] public section

namespace TriangleFree.Graph
open Forest Stage Wiring
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {w : Vec m} {M : Word m}
    {T : Finset G.Page} {B : Stage n} {r : ℕ}
    {rep : (Model.mk (vacuous n) T w).Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout G w}

/-- For each common record there is one lift simultaneously paying
every available local restriction. Its excesses share a single budget.
In a tie even each individual payment is exact. The lift may depend
on the common record, so this is not yet a local trail certificate. -/
theorem PricedForest.payment (f : G.PricedForest M w T)
    (h : Assembly (atGraph G w T) B r rep M () D Z L) :
    ∃ t : D.I → D.I → Transcript n m → ℚ,
      (∀ z, G.Admissible M z → ∀ i j x y,
        G.Completed M (L.B i) (L.C i) x z → G.Completed M (L.B j) (L.C j) y z →
          t i j x = -t j i y) ∧
      ∀ z, G.Admissible M z → ∃ Y : D.State,
        (D.complete G).Valid (D.reference G (reported z) Y) ∧
        (∀ v, D.load Y v = G.degree (reported z) v) ∧
        (∀ i x, G.Completed M (L.B i) (L.C i) x z →
          L.bill t M i x ≤ (D.cell i).F (Y i) - (D.cell i).F (Z i) ∧
          (value w (reported z) = value w M →
            L.bill t M i x = (D.cell i).F (Y i) - (D.cell i).F (Z i))) ∧
        ∀ (I : Finset D.I) (x : D.I → Transcript n m),
          (∀ i ∈ I, G.Completed M (L.B i) (L.C i) (x i) z) →
          (∑ i ∈ I, L.surplus t M Z Y i (x i)) ≤ value w M - value w (reported z) := by
  obtain ⟨t,bill⟩ := h.report
  have rep' : L.Report Z G M id t := bill
  have best (Y : D.State) (hy : D.Valid Y) (cap : ∀ i, D.load Y i ≤ 2) :
      D.score Y ≤ value w M := by
    have le := h.upper () hy (fun i => (add_zero _).le.trans (cap i))
    exact (add_zero _).symm.le.trans (le.trans f.1.le)
  refine ⟨t,rep'.reverse,fun z hz => ?_⟩
  obtain ⟨Y,valid,load,nn,total,paid⟩ := rep'.tight h.reference.2.2 best hz
  refine ⟨Y,(D.complete_read G hz.feasible valid load).1,load,fun i x read => ?_,fun I x reads => ?_⟩
  · obtain ⟨eq,tie⟩ := paid i x read
    exact ⟨sub_nonneg.mp ((nn i).trans eq.ge),tie⟩
  rw [Finset.sum_congr rfl fun i hi => (paid i (x i) (reads i hi)).1]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => nn i)).trans total

end TriangleFree.Graph
