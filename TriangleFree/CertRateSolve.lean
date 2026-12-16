-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertRateRows
public import TriangleFree.CertEliminate

@[expose] public section

/-!
Use a variable for each port and each test row. One inequality
per accepted local word makes the reference optimal at that gate.
Only tight rows are used and their fees must be nonnegative.
-/
namespace TriangleFree.Dual.Rates

variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
    {F : Table n m ℚ} {R T : Family n m}

theorem solve (h : Exact W S F R A) (active : T = tightRows R A) :
    ∃ w : Variables n m → ℚ, (∀ r ∈ T, 0 ≤ w (.inr r)) ∧
      ∀ v, ∀ U ∈ S v, (∑ j, w j * (gate W S A F T v U).1 j) ≤ -gain S A (atom v U) F := by
  classical
  let G := Finset.univ.biUnion (fun v => (S v).image (gate W S A F T v))
  let C := G ∪ T.image charge
  have ok (z) (hz : z ∈ C) : Witness W S A F T z.1 z.2 := by
    rcases Finset.mem_union.mp hz with src | req
    · obtain ⟨v,_,hit⟩ := Finset.mem_biUnion.mp src
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hit
      exact Witness.gate_row v U
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp req
    exact Witness.charge_row r
  have base : ∀ c d, Witness W S A F T c d → c = 0 → 0 ≤ d := by
    rw [active]
    exact Witness.base h
  obtain ⟨w,good⟩ := Separation.finite_feasible _ base Witness.closed C ok
  refine ⟨w,?_,?_⟩
  · intro r hr
    have nonneg := good _ (Finset.mem_union_right G (Finset.mem_image_of_mem charge hr))
    simpa [charge,mul_ite] using nonneg
  intro v U hU
  exact good _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨v,Finset.mem_univ _,Finset.mem_image_of_mem _ hU⟩))

end TriangleFree.Dual.Rates
