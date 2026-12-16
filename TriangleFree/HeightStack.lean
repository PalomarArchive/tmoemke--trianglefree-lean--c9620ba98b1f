-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleStep
public import TriangleFree.LiveAccounting

@[expose] public section

/-!
Arbitrary recorded cuts satisfy the strengthened variation invariant.
At current prices we may still omit every vanishing row. In particular
tying or dropping several charges at once needs no perturbation.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {E : Finset (Finset (Port n m))}

theorem Bare.freeRegular (bare : X.Bare) : X.L.FreeRegular X.S X.G X.L.groups := by
  rw [bare.groups]
  exact X.B.regular.free

theorem Stacked.freeRegular (h : X.Stacked) : X.L.FreeRegular X.S X.G X.L.groups := by
  obtain ⟨_,_,bare,stack⟩ := h
  exact stack.freeRegular bare.freeRegular

theorem Stacked.freeAt (h : X.Stacked) {p : Port n m → ℝ} (legal : X.L.Legal p)
    (zero : ∀ g ∈ X.L.groups, g ∈ E → ∀ a ∈ g, p a = 0) :
    X.L.FreeRegular X.S (shift X.G p) E :=
  (h.freeRegular.mono (fun _ hg _ => hg)).shift legal zero

theorem Stacked.freeCurrent (h : X.Stacked)
    (zero : ∀ g ∈ X.L.groups, g ∈ E → ∀ a ∈ g, X.p a = 0) :
    X.L.FreeRegular X.S X.current E :=
  h.freeAt X.now.funds.legal zero

theorem Stacked.push (h : X.Stacked) {T : X.L.Round k} {r : Port n m}
    (step : X.Step T Y r) : Y.Stacked := by
  obtain ⟨P,i,bare,stack⟩ := h
  exact ⟨P,i+1,bare,.push stack step⟩

theorem Stacked.refresh (h : X.Stacked) {p A c} (act : Active X.L X.S X.G p A c) :
    (X.refresh act).Stacked := by
  obtain ⟨P,i,bare,stack⟩ := h
  exact ⟨P,i,bare,.move stack act⟩

end TriangleFree.Search.Position
