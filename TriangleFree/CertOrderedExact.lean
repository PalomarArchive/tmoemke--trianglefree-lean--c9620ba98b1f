-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertByOrder
public import TriangleFree.CertDecodeStack

@[expose] public section

/-!
A positive aligned terminal state of an ordered search has a lift
with every historical row tight. The search may have changed the
order of tied insertions and removed expired rows in earlier phases.
-/
namespace TriangleFree.Search.Position.Ordered
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X : Position W D K}

theorem certificate (h : P.Ordered X) (pos : X.Positive) (aligned : X.Aligned) :
    ∃ A, X.B.project A = X.A ∧ Feasible W D A ∧ X.value = eval A K ∧ Dual.Exact W D K X.H A := by
  obtain ⟨_,_,track,⟨L,hist,rfl⟩,_⟩ := h
  have bare := hist.projection.bare
  obtain ⟨_,path⟩ := hist.projection.gates.decode (track.exposure pos)
  exact path.exact aligned bare.empty bare.identity bare.wire

theorem exact (h : P.Ordered X) (pos : X.Positive) (aligned : X.Aligned) :
    ∃ A, Feasible W D A ∧ X.value = eval A K := by
  obtain ⟨A,_,feas,price,_⟩ := h.certificate pos aligned
  exact ⟨A,feas,price⟩

end TriangleFree.Search.Position.Ordered
