-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertByOrder
public import TriangleFree.CertBatchStack
public import TriangleFree.CertBatchCarry
public import TriangleFree.CertBatchLower
public import TriangleFree.CertSplit
public import TriangleFree.BatchRestore

@[expose] public section

/-!
The reserve and the row order at a positive restart. Deleting a
suffix with zero fees leaves every ancestor sum unchanged, including
the heights of retained children whose parents have disappeared.
-/
namespace TriangleFree.Search
open TriangleFree.Dual HeightOrder

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Z P V : Position W D K} {Y : Cut W D K} {R : Family n m}

namespace Cut.BatchState
open Position (ancestors mem_ancestors rowHeight)

variable (s : Y.BatchState Z V)

theorem funded (pos : ∀ a ∈ Y.H, 0 < V.payment.fee a) : (Y.realize s.now).FundedRows :=
  fun a ha => (pos _ ha).trans_eq (s.fees a ha).symm

theorem positive (pos : ∀ a ∈ Y.H, 0 < V.payment.fee a) : (Y.realize s.now).Positive := by
  rintro p ⟨g,hg,hp⟩
  exact (s.funded pos _ (Y.B.frame.old g hg)).trans_eq
    ((Y.realize s.now).payment.live g hg p hp)

theorem heights (sub : Y.H ⊆ V.H) (zero : ∀ a ∈ V.H, a ∉ Y.H → V.payment.fee a = 0) :
    (Y.realize s.now).rowHeight = V.rowHeight := by
  funext a
  change (∑ b ∈ ancestors Y.H a, (Y.realize s.now).payment.fee b) =
    ∑ b ∈ ancestors V.H a, V.payment.fee b
  rw [Finset.sum_congr rfl (fun b hb => s.fees b (mem_ancestors.mp hb).1)]
  refine Finset.sum_subset (fun b hb => ?_) (fun b hb out => ?_)
  · obtain ⟨hy,h⟩ := mem_ancestors.mp hb
    exact mem_ancestors.mpr ⟨sub hy,h⟩
  obtain ⟨hv,h⟩ := mem_ancestors.mp hb
  exact zero _ hv fun hy => out (mem_ancestors.mpr ⟨hy,h⟩)

end Cut.BatchState

namespace Position

def ReadyOrder (P X : Position W D K) (R : Family n m) :=
  X.FundedRows ∧ R ⊆ X.H ∧ Lower R X ∧ P.Ordered X

theorem ReadyOrder.initial (base : P.Bare) : P.ReadyOrder P P.H :=
  ⟨by simp [FundedRows,base.empty],Finset.Subset.refl _,fun _ h _ _ _ => h,.start base⟩

theorem Ordered.bound (h : P.Ordered X) : X.H.card ≤ n*m := by
  obtain ⟨_,_,_,⟨_,hist,_⟩,_⟩ := h
  obtain ⟨i,st⟩ := hist.projection.gates.stack
  have eq := st.accounting.2
  rw [hist.projection.bare.empty,Finset.card_empty,zero_add] at eq
  exact eq.trans_le st.length

end Position
end TriangleFree.Search
