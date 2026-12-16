-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ShiftInitialFill
public import TriangleFree.ShiftApply

@[expose] public section

/-! A safe partition for every pair of original words gives reservation
exchange for every signed objective, before any replacement is made. -/
namespace TriangleFree.Graph
open Finset Forest
variable {n m : ℕ} {G : Graph n m} {T : Finset G.Page}

theorem PacketLaw.jump (h : G.PacketLaw T) (w : Vec m) :
    (Forest.Model.mk (vacuous n) T w).Jump := by
  apply Forest.Model.jump_of_step
  rintro i r s ⟨X,⟨⟩⟩ ⟨Y,⟨⟩⟩ hr hs lt hx hy
  have capX : ∀ v, G.degree X v + r v ≤ 2 := by
    simpa only [Admits,vacuous,add_zero] using hx.2
  have capY : ∀ v, G.degree Y v + s v ≤ 2 := by
    simpa only [Admits,vacuous,add_zero] using hy.2
  obtain ⟨B,hB⟩ := h X Y (initial_degree_le G hr capX) (initial_degree_le G hs capY)
    hx.1 hy.1
  let d (u : ↥B) := ∑ e ∈ u.val, G.edgeShift X Y e
  obtain ⟨U,z,step,neg,fits,par,left,right⟩ :=
    initial_fill G hr hs lt capX capY d (fun u => hB.small _ u.property) hB.even hB.total
  obtain ⟨A,C,a,c,sp,da,dc⟩ := hB.apply U
  refine ⟨z,step,neg,fits,par,G.packet_output sp ⟨a,?_⟩ ⟨c,?_⟩⟩
  · intro v
    simpa only [vacuous,add_zero,da,d] using left v
  · intro v
    simpa only [vacuous,add_zero,dc,d] using right v

theorem PacketLaw.exchange (h : G.PacketLaw T) (w : Vec m) :
    (Forest.Model.mk (vacuous n) T w).Exchange :=
  Forest.Model.Jump.exchange (h.jump w)

end TriangleFree.Graph
