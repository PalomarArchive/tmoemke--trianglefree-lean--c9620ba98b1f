-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertResolution
public import TriangleFree.CertGlobal

@[expose] public section

/-!
The laminar dual theorem for feasible rational exchange systems.
No hypothesis about how to resolve a collision, order a block or
restore a gate is needed. The bound counts price segments in the
perturbed search, independently of the values of the scores.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {F : Table n m ℚ}
    {K : Table n m ℝ} {Z : Assignment n m}

namespace Position

theorem bounded_search {P : Position W D K} (feas : Feasible W D Z)
    (blank : P.Blank) (mid : P.Between) :
    ∃ X j l i k A, Iterations P.ReadyOrder P X j l i k ∧
      k ≤ (n*m/2)*(n*m+1)*(n*m+1)*width n m ∧ X.Aligned ∧
      X.B.project A = X.A ∧ Feasible W D A ∧ X.value = eval A K ∧ Dual.Exact W D K X.H A :=
  ordered_search P.resolve_ties feas blank mid

theorem Ordered.terminal {P X : Position W D K}
    (ordered : P.Ordered X) (pos : X.Positive) (aligned : X.Aligned) :
    ∃ T : Terminal W D K, T.rows = X.H ∧ T.rows.card ≤ n*m ∧
      X.B.project T.assignment = X.A := by
  obtain ⟨_,_,track,⟨L,hist,rfl⟩,_⟩ := ordered
  have bare := hist.projection.bare
  obtain ⟨_,path⟩ := hist.projection.gates.decode (track.exposure pos)
  obtain ⟨A,recov,projects⟩ := path.restore aligned
  have agrees : Agrees W A := by
    intro a
    have e := recov.wires a
    rwa [bare.identity,bare.wire] at e
  have one := fun r (hr : r ∈ X.H) => (ones_eq_one A r).mp
    (recov.rows r hr (by simp [bare.empty]))
  let t : Terminal W D K := ⟨X.H,_,X.B.frame.hist,X.payment.π,X.payment.anti,
    X.payment.fee,X.payment.nonneg,A,agrees,one,recov.peak⟩
  obtain ⟨k,st⟩ := hist.projection.gates.stack
  have size := st.accounting.2
  rw [bare.empty,Finset.card_empty,zero_add] at size
  exact ⟨t,rfl,size.trans_le st.length,projects⟩

end Position

theorem perturbed_terminal (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z)
    {d : Port n m → ℝ} (ind : IndependentOn Finset.univ d) :
    ∃ T : Terminal W D (perturb F d), T.rows.card ≤ n*m := by
  obtain ⟨P,blank,mid⟩ := Position.initial_position exchange feas ind
  obtain ⟨X,_,_,_,_,_,past,_,aligned,_⟩ := Position.bounded_search feas blank mid
  obtain ⟨valid,between,_⟩ := past.state
  obtain ⟨T,_,size,_⟩ := valid.2.2.2.terminal between.1 aligned
  exact ⟨T,size⟩

theorem finish_after_first (exchange : ∀ v, Exchange (D v) (F v))
    (feas : Feasible W D Z) : FinishAfterFirst W D F := by
  intro d ind _ _
  obtain ⟨T,_⟩ := perturbed_terminal exchange feas ind
  exact ⟨T⟩

/-- Exact rational laminar duality, including degenerate scores. -/
theorem laminar_dual (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D Z) :
    ∃ R A, Dual.Exact W D F R A :=
  exact_of_ties exchange feas (fun _ _ P _ _ => P.resolve_ties)

end TriangleFree.Search
