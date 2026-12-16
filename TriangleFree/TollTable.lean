-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TollBase

@[expose] public section

/-! Exact terminal scores before and after a list of parity projections.
The witness includes both the slot word and the chosen graph edges. -/
namespace TriangleFree.Graph
open Finset
open scoped Classical
variable {n m l : ℕ} (G : Graph n m) (f : Fin l → Fin n) (c : Word m → ℚ)
    {A : Word l} {X : Word m}

theorem slot_max (ha : A ∈ G.terminalSet f) :
    ∃ X, G.Slots f A X ∧ G.terminalPay f c A = c X := by
  have ne : (G.slotSet f A).Nonempty := (mem_filter.mp ha).2
  obtain ⟨X,hx,eq⟩ := exists_mem_eq_sup' ne c
  exact ⟨X,(mem_filter.mp hx).2,by rw [terminalPay,dite_eq_left ne,eq]⟩

theorem slot_le (hx : G.Slots f A X) :
    A ∈ G.terminalSet f ∧ c X ≤ G.terminalPay f c A := by
  have mem : X ∈ G.slotSet f A := mem_filter.mpr ⟨mem_univ _,hx⟩
  have ne : (G.slotSet f A).Nonempty := ⟨X,mem⟩
  refine ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,?_⟩
  rw [terminalPay,dite_eq_left ne]
  exact le_sup' c mem

theorem projected_mem (L : List (ParitySite l)) (Z : Word l) :
    Z ∈ (G.terminalSet f).image (ParitySites.project L) ↔
      ∃ A X, G.Slots f A X ∧ ParitySites.project L A = Z := by
  constructor
  · intro hz
    obtain ⟨A,ha,eq⟩ := mem_image.mp hz
    obtain ⟨X,hx⟩ := (mem_filter.mp ha).2
    exact ⟨A,X,(mem_filter.mp hx).2,eq⟩
  · rintro ⟨A,X,hx,eq⟩
    exact mem_image.mpr ⟨A,(G.slot_le f (fun _ => 0) hx).1,eq⟩

theorem terminal_projection (L : List (ParitySite l))
    (ex : Exchange (G.terminalSet f) (G.terminalPay f c)) :
    ∃ J : Word l → ℚ, Exchange ((G.terminalSet f).image (ParitySites.project L)) J ∧
      (∀ A X, G.Slots f A X → c X ≤ J (ParitySites.project L A)) ∧
      ∀ Z ∈ (G.terminalSet f).image (ParitySites.project L),
        ∃ A X, G.Slots f A X ∧ ParitySites.project L A = Z ∧ c X = J Z := by
  have fibers := ParitySites.fiber L (G.terminalSet f) (G.terminalPay f c)
  refine ⟨_,ParitySites.exchange L ex,?_,?_⟩
  · intro A X hx
    obtain ⟨ha,le⟩ := G.slot_le f c hx
    exact le.trans (fibers.bound A ha)
  · intro Z hz
    obtain ⟨A,ha,eq,pay⟩ := fibers.attained Z hz
    obtain ⟨X,hx,att⟩ := G.slot_max f c ha
    exact ⟨A,X,hx,eq,att.symm.trans pay⟩

end TriangleFree.Graph
