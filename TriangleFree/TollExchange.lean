-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TollTable
public import TriangleFree.TollBits
public import TriangleFree.TollShift

@[expose] public section

/-! Used-degree words give a valuation with an arbitrary number of
distinguishable labels per vertex. A same-site move only changes labels.
Every other move switches one conformal part of the ordinary edges. -/
namespace TriangleFree.Graph
open Finset Forest
variable {n m l : ℕ} (G : Graph n m) (f : Fin l → Fin n) (c : Word m → ℚ)
  {A B : Word l} {i : Fin l}

theorem terminal_increase (h : G.SwapAt c) (ha : A ∈ G.terminalSet f)
    (hb : B ∈ G.terminalSet f) (ai : A i = false) (bi : B i = true) :
    ExchangeAt (G.terminalSet f) (G.terminalPay f c) A B i := by
  obtain ⟨X,⟨cx,dx⟩,px⟩ := G.slot_max f c ha
  obtain ⟨Y,⟨cy,dy⟩,py⟩ := G.slot_max f c hb
  rcases le_or_gt (Tag.load f B (f i)) (Tag.load f A (f i)) with le|lt
  · obtain ⟨j,ne,diff,mx,my⟩ := Tag.partner_zero ai bi le
    have ax : G.Slots f (flip A i j) X := ⟨cx,dx.trans mx.symm⟩
    have by' : G.Slots f (flip B i j) Y := ⟨cy,dy.trans my.symm⟩
    obtain ⟨ma,la⟩ := G.slot_le f c ax
    obtain ⟨mb,lb⟩ := G.slot_le f c by'
    exact ⟨j,ne,diff,ma,mb,by rw [px,py]; exact add_le_add la lb⟩
  rw [← dx,← dy] at lt
  obtain ⟨U,V,z,step,even,fit,neg,du,dv,cu,cv,pay⟩ := h X Y cx cy (f i) lt
  rw [dx,dy] at fit
  obtain ⟨j,ne,diff,mx,my⟩ := Tag.partner ai bi step even fit neg
  have au : G.Slots f (flip A i j) U := ⟨cu,by rw [mx,du,dx]⟩
  have bv : G.Slots f (flip B i j) V := ⟨cv,by rw [my,dv,dy]⟩
  obtain ⟨ma,la⟩ := G.slot_le f c au
  obtain ⟨mb,lb⟩ := G.slot_le f c bv
  exact ⟨j,ne,diff,ma,mb,by rw [px,py]; exact pay.trans (add_le_add la lb)⟩

theorem terminal_exchange (h : G.SwapAt c) :
    Exchange (G.terminalSet f) (G.terminalPay f c) := by
  intro U hu V hv i ne
  cases ui : U i <;> cases vi : V i
  · exact (ne (ui.trans vi.symm)).elim
  · exact G.terminal_increase f c h hu hv ui vi
  · obtain ⟨j,n,d,x,y,le⟩ := G.terminal_increase f c h hv hu vi ui
    exact ⟨j,n,d.symm,y,x,by rw [add_comm,add_comm (G.terminalPay f c (flip U i j))]; exact le⟩
  · exact (ne (ui.trans vi.symm)).elim

theorem toll_valuation (w : Vec m) (D : G.Page → ℚ) (η : Vec n)
    (pos : ∀ K, 0 ≤ D K) (nn : ∀ v, 0 ≤ η v) (L : List (ParitySite l)) :
    ∃ J : Word l → ℚ, Exchange ((G.terminalSet f).image (ParitySites.project L)) J ∧
      (∀ A X, G.Slots f A X → G.toll w D η X ≤ J (ParitySites.project L A)) ∧
      ∀ Z ∈ (G.terminalSet f).image (ParitySites.project L),
        ∃ A X, G.Slots f A X ∧ ParitySites.project L A = Z ∧ G.toll w D η X = J Z :=
  G.terminal_projection f _ L (G.terminal_exchange f _ (G.toll_swap w D η pos nn))

end TriangleFree.Graph
