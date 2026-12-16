-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireReportJoin
public import TriangleFree.WireReportShared
public import TriangleFree.WireReportBook
public import TriangleFree.WireReportLast

@[expose] public section

/-! Payment of a whole record through the actual assembly, preserving
its entire open load vector. No report needs to be completed at every
gate, and the transfers are fixed before reports are given. -/
namespace TriangleFree.Forest.Stage
open Graph Finset Wiring
open scoped Classical
variable {n k : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {X : Word A.edges} {c : A.choices} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}

theorem Assembly.report_embed (h : Assembly A B r rep X c D Z L)
    (G : Graph n k) (M : Word k) (edge : Fin A.edges → Fin k)
    (same : ∀ i, A.graph.edge i = G.edge (edge i)) (eq : X = M ∘ edge) :
    ∃ transfer, L.Report Z G M edge transfer := by
  induction h with
  | stop A X c _ _ sep Z read =>
    subst X
    refine ⟨fun _ _ _ => 0,fun _ _ _ => (neg_zero (G := ℚ)).symm,
      fun _ _ _ _ _ _ => rfl,?_⟩
    intro x _ hx
    obtain ⟨Y,valid,loads,gain⟩ := Panel.Layout.report_last sep read (hx.renumber same)
    refine ⟨Y,valid,loads,fun i => ?_⟩
    rw [sum_const_zero,add_zero]
    exact gain i
  | @more A B S T a b d own p r H inc page R l ev C rep X c hx px J U read y fit D Z L _ ih =>
    subst X
    obtain ⟨q,hq⟩ := R.allocate l ev (Model.optimal_cap hx) (Model.optimal_avoid hx T)
    obtain ⟨t,tail⟩ := ih (edge ∘ inc) (fun i => (C.same i).trans (same _)) rfl
    have head := read.report R l ev hx px hq same
    refine ⟨_,Panel.Layout.report_prepend (w := A.model.w) C ?_ head tail⟩
    intro W v
    rw [A.model.occupied_cast,C.degree,add_comm]

theorem Assembly.report (h : Assembly A B r rep X c D Z L) :
    ∃ transfer, L.Report Z A.graph X id transfer :=
  h.report_embed A.graph X id (fun _ => rfl) rfl

theorem Assembly.report_gates (h : Assembly A B r rep X c D Z L) :
    ∃ transfer : D.I → D.I → Transcript n A.edges → ℚ,
      (∀ z, A.graph.Admissible X z → ∀ i j x y,
        A.graph.Completed X (L.B i) (L.C i) x z → A.graph.Completed X (L.B j) (L.C j) y z →
        transfer i j x = -transfer j i y) ∧
      ∀ i x z, A.graph.Completed X (L.B i) (L.C i) x z →
        ∃ Y ∈ (D.cell i).S,
          (∑ e, L.coeff i e * (bit (reported x e) - bit (X e))) +
            (∑ j, transfer i j x) ≤ (D.cell i).F Y - (D.cell i).F (Z i) := by
  obtain ⟨transfer,bill⟩ := h.report
  exact ⟨transfer,bill.reverse,fun _ _ _ c => bill.at_chart c⟩

theorem Assembly.report_common (h : Assembly A B r rep X c D Z L) :
    ∃ transfer : D.I → D.I → Transcript n A.edges → ℚ,
      (∀ z, A.graph.Admissible X z → ∀ i j x y,
        A.graph.Completed X (L.B i) (L.C i) x z → A.graph.Completed X (L.B j) (L.C j) y z →
        transfer i j x = -transfer j i y) ∧
      ∀ z, A.graph.Admissible X z → ∃ Y : D.State, D.Valid Y ∧
        (∀ v, D.load Y v = A.graph.degree (reported z) v) ∧
        ∀ i x, A.graph.Completed X (L.B i) (L.C i) x z →
          (∑ e, L.coeff i e * (bit (reported x e) - bit (X e))) +
            (∑ j, transfer i j x) ≤ (D.cell i).F (Y i) - (D.cell i).F (Z i) := by
  obtain ⟨transfer,bill⟩ := h.report
  exact ⟨transfer,bill.reverse,fun _ ok => bill.common (fun _ => rfl) ok⟩

end TriangleFree.Forest.Stage
