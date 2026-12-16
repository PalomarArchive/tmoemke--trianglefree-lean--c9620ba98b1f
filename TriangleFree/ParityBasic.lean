-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Valuation

@[expose] public section

/-! Projection of two bits to their parity. The second coordinate is fixed to zero. -/
namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ}

def parWord (i j : Fin m) (X : Word m) : Word m :=
  fun k => if k = i then xor (X i) (X j) else if k = j then false else X k

def parDomain (i j : Fin m) (S : Finset (Word m)) : Finset (Word m) :=
  S.image (parWord i j)

/-- Maximize the original objective on each fiber. The value off the
projected domain is immaterial. -/
noncomputable def parValue (i j : Fin m) (S : Finset (Word m)) (F : Word m → 𝕂)
    (U : Word m) : 𝕂 :=
  let T := S.filter fun X => parWord i j X = U
  if h : T.Nonempty then F (T.exists_max_image F h).choose else 0

variable {i j : Fin m} {S : Finset (Word m)}

omit [IsStrictOrderedRing 𝕂] in
theorem le_parValue (F : Word m → 𝕂) {X : Word m} (hX : X ∈ S) :
    F X ≤ parValue i j S F (parWord i j X) := by
  let T := S.filter fun Z => parWord i j Z = parWord i j X
  have hx : X ∈ T := Finset.mem_filter.mpr ⟨hX, rfl⟩
  have ht : T.Nonempty := ⟨X, hx⟩
  unfold parValue
  dsimp only
  rw [dite_eq_left ht]
  exact (T.exists_max_image F ht).choose_spec.2 X hx

omit [IsStrictOrderedRing 𝕂] in
theorem parValue_attained (F : Word m → 𝕂) {U : Word m} (hU : U ∈ parDomain i j S) :
    ∃ X ∈ S, parWord i j X = U ∧ F X = parValue i j S F U := by
  obtain ⟨Y, hy, he⟩ := Finset.mem_image.mp hU
  let T := S.filter fun Z => parWord i j Z = U
  have ht : T.Nonempty := ⟨Y, Finset.mem_filter.mpr ⟨hy, he⟩⟩
  have hm := Finset.mem_filter.mp (T.exists_max_image F ht).choose_spec.1
  refine ⟨_, hm.1, hm.2, ?_⟩
  unfold parValue
  dsimp only
  rw [dite_eq_left ht]

/-- Merging two positions removes two disagreements if both were different,
and leaves the distance unchanged otherwise. -/
theorem parWord_dist (hij : i ≠ j) (X Y : Word m) :
    dist X Y = dist (parWord i j X) (parWord i j Y) +
      (if X i ≠ Y i ∧ X j ≠ Y j then 2 else 0) := by
  let f (k : Fin m) : ℕ := if X k = Y k then 0 else 1
  let g (k : Fin m) : ℕ := if parWord i j X k = parWord i j Y k then 0 else 1
  let T := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hrest : ∑ k ∈ T, f k = ∑ k ∈ T, g k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
    simp [f, g, parWord, hkj, (Finset.mem_erase.mp hki).1]
  have hpair : f j + f i = g j + g i + (if X i ≠ Y i ∧ X j ≠ Y j then 2 else 0) := by
    simp [f, g, parWord, hij.symm]
    cases X i <;> cases X j <;> cases Y i <;> cases Y j <;> decide
  unfold T at hrest
  change ∑ k, f k = (∑ k, g k) + _
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i), ← Finset.sum_erase_add _ f hj,
    ← Finset.sum_erase_add _ g (Finset.mem_univ i), ← Finset.sum_erase_add _ g hj,
    hrest, Nat.add_assoc, hpair]
  simp only [Nat.add_assoc]

theorem even_parDomain (hij : i ≠ j) (h : EvenDomain S) : EvenDomain (parDomain i j S) := by
  intro U hu V hv
  obtain ⟨X, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨Y, hy, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k, hk⟩ := h X hx Y hy
  rw [parWord_dist hij X Y] at hk
  split at hk
  · exact ⟨k - 1, by omega⟩
  · exact ⟨k, by omega⟩

end TriangleFree
