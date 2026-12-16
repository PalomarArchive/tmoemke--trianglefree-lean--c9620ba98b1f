-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyTable
public import TriangleFree.ParitySystem

@[expose] public section

/-! A wired family of gates acts on the forest through its free terminals.
The occupancy keeps the entire feasible assignment. Only its encoding
maximizes the score over internal choices at a given boundary. -/

namespace TriangleFree.Forest.Tag
open Finset Graph Dual ParitySystem
variable {n g m : ℕ} (W : Wires g m) (S : Domain g m) (F : Table g m ℚ)
  (loc : Fin (g*m) → Fin n) (mask : Word (g*m))
  (z : ∃ Z ∈ solutions W S, complementWord mask (free W Z) = (fun _ => false) ∧
    weight F Z = 0)

def network : Occupancy n ↥(solutions W S) where
  load b := load loc (complementWord mask (free W b.val))
  score b := weight F b.val
  nonneg b v := by
    obtain ⟨k,hk⟩ := load_natural loc (complementWord mask (free W b.val)) v
    exact hk.symm ▸ Nat.cast_nonneg k
  empty := by
    obtain ⟨Z,hZ,zero,scoreZero⟩ := z
    refine ⟨⟨Z,hZ⟩,fun v => ?_,scoreZero⟩
    change load loc (complementWord mask (free W Z)) v = 0
    rw [zero]
    simp [load,bit]

noncomputable def network_encoding (ex : ∀ v, Exchange (S v) (F v)) :
    Encoding (network W S F loc mask z) (g*m) where
  loc := loc
  S := (boundaries W S).image (complementWord mask)
  F := fun X => score W S F (complementWord mask X)
  exchange := exchange_complement (ParitySystem.valuation W ex).2.1 mask
  even X hX := by
    obtain ⟨Z,hZ,zero,_⟩ := z
    refine load_even_of_exchange loc
      (exchange_complement (ParitySystem.valuation W ex).2.1 mask) ?_ hX
    exact mem_image.mpr ⟨free W Z,mem_image_of_mem _ hZ,zero⟩
  read b := by
    refine ⟨complementWord mask (free W b.val),
      mem_image_of_mem _ (mem_image_of_mem _ b.property),rfl,?_⟩
    rw [complement_twice]
    exact (ParitySystem.fiber W S F).bound _ b.property
  write X hX := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hX
    obtain ⟨Z,hZ,e,r⟩ := (ParitySystem.fiber W S F).attained U hU
    refine ⟨⟨Z,hZ⟩,?_,?_⟩
    · change load loc (complementWord mask (free W Z)) = _
      rw [e]
    rw [complement_twice]
    exact r.ge

end TriangleFree.Forest.Tag
