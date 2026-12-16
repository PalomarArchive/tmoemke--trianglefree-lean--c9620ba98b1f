-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Valuation

@[expose] public section

/-! Affine changes of a gate table and fixing bits. -/
namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem flip_value_pair (p : Prices 𝕂 m) {X Y : Word m} {i j : Fin m}
    (hi : X i ≠ Y i) (hj : X j ≠ Y j) :
    pay p (flip X i j) + pay p (flip Y i j) = pay p X + pay p Y := by
  unfold pay
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = i ∨ k = j
  · have ne : X k ≠ Y k := by rcases h with rfl | rfl <;> assumption
    simp only [flip, ite_eq_left h]
    cases a : X k <;> cases b : Y k <;> simp_all [asScalar, add_comm]
  · simp [flip, h]

theorem exchange_adjust (h : Exchange S F) (p : Prices 𝕂 m) : Exchange S (adjust F p) := by
  intro X hx Y hy i hi
  obtain ⟨j, ne, hj, ha, hb, score⟩ := h X hx Y hy i hi
  refine ⟨j, ne, hj, ha, hb, ?_⟩
  unfold adjust
  linarith [flip_value_pair p hi hj]

theorem max_exchange (h : Exchange S F) {X Y : Word m} (hx : MaxWord S F X)
    (hy : MaxWord S F Y) {i : Fin m} (hi : X i ≠ Y i) :
    ∃ j, j ≠ i ∧ X j ≠ Y j ∧ MaxWord S F (flip X i j) ∧ MaxWord S F (flip Y i j) := by
  obtain ⟨j, ne, hj, ha, hb, score⟩ := h X hx.1 Y hy.1 i hi
  exact ⟨j, ne, hj, ⟨ha, fun Z hz => by linarith [hx.2 Z hz, hy.2 _ hb]⟩,
    ⟨hb, fun Z hz => by linarith [hy.2 Z hz, hx.2 _ ha]⟩⟩

abbrev fixed (X : Word m) (I : Finset (Fin m)) (Z : Word m) : Prop := ∀ i ∈ I, X i = Z i

omit [IsStrictOrderedRing 𝕂] in
theorem exchange_fixed (h : Exchange S F) (A : Word m) (I : Finset (Fin m)) :
    Exchange (S.filter (fixed A I)) F := by
  intro X hx Y hy i hi
  obtain ⟨mx, fx⟩ := Finset.mem_filter.mp hx
  obtain ⟨my, fy⟩ := Finset.mem_filter.mp hy
  obtain ⟨j, ne, hj, ha, hb, score⟩ := h X mx Y my i hi
  have keep (k) (hk : k ∈ I) : ¬ (k = i ∨ k = j) := by
    have e := (fx k hk).symm.trans (fy k hk)
    rintro (rfl | rfl) <;> contradiction
  refine ⟨j, ne, hj, Finset.mem_filter.mpr ⟨ha, ?_⟩, Finset.mem_filter.mpr ⟨hb, ?_⟩, score⟩
  · exact fun k hk => by simp [flip, keep k hk, fx k hk]
  · exact fun k hk => by simp [flip, keep k hk, fy k hk]

end TriangleFree
