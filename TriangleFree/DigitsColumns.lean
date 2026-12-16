-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DigitsGenerate
public import TriangleFree.IndexStars

@[expose] public section

namespace TriangleFree

theorem Query.Table.countedSets {α : Type} [DecidableEq α] (X : Table α) (k : ℕ) :
    (X.countedBounded k).1 = (X.sets k).entries.map Subtype.val := by
  rw [(X.countedBounded_spec k).1, Query.Table.sets]
  simp only [List.map_pmap]
  rw [List.pmap_eq_map (f := fun a : Finset α => a)]
  exact (List.map_id _).symm

namespace Graph
open Query

theorem starPart_visits (m : ℕ) :
    ((Table.fin m).countedBounded 2).2 ≤ 6 * (m+1)^2 := by
  simpa [Table.fin] using ((Table.fin m).countedBounded_spec 2).2

set_option synthInstance.maxSize 1024 in
/-- The measured enumerator gives the column labels in order. The
polynomial visit bound includes unsuccessful search branches. -/
theorem column_visits (n m k : ℕ) :
    let X := Table.fin n
    let Y := starTable m
    let run := (X.prod Y).countedBounded k
    run.1 = (X.columns Y k).entries.map Subtype.val ∧
    run.2 ≤ 2 * (k+1) * (n * ((m+1)^4 * 4 * 3^8) + 1)^k := by
  intro X Y
  refine ⟨(X.prod Y).countedSets k, ((X.prod Y).countedBounded_spec k).2.trans ?_⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [Table.prod,List.length_product,X,Table.fin,List.length_finRange]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (starTable_length m)) _

end Graph
end TriangleFree
