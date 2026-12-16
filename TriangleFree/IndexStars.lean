-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexMatrix
public import TriangleFree.StarSystem

@[expose] public section

/-! A direct generator for the star matrix, parametrized by the test on
bounded records. The row, column and answer counts include the empty
transcript and all orientations. -/
namespace TriangleFree.Graph
open Query

def tagTable : (k : ℕ) → Table (Fin k → Fin 3)
  | 0 => ⟨[Fin.elim0], fun x => List.mem_singleton.mpr (funext fun i => i.elim0), by simp⟩
  | k+1 => ((Table.fin 3).prod (tagTable k)).transport (Fin.consEquiv fun _ => Fin 3)

def starTable (m : ℕ) : Table (Star m) :=
  let parts := (Table.fin m).sets 2
  parts.prod (parts.prod (Table.flags.prod (Table.flags.prod (tagTable 8))))

theorem starTable_length (m : ℕ) :
    (starTable m).entries.length ≤ (m+1)^4 * 4 * 3^8 :=
  (starTable m).length_eq.trans_le (star_card_le m)

set_option synthInstance.maxSize 1024

def indexedDim (n m k : ℕ) : ℕ :=
  ((Table.fin n).columns (starTable m) k).entries.length

def indexedRows (n m k : ℕ) : ℕ :=
  ((Table.fin n).rows (starTable m) k m).entries.length

theorem indexedDim_eq (n m k : ℕ) : indexedDim n m k = starDim n m k :=
  ((Table.fin n).columns (starTable m) k).length_eq

theorem indexedRows_eq (n m k : ℕ) : indexedRows n m k = starRows n m k :=
  ((Table.fin n).rows (starTable m) k m).length_eq

theorem indexedDim_bound (n m k : ℕ) :
    indexedDim n m k ≤ (n * ((m+1)^4 * 4 * 3^8) + 1)^k :=
  (indexedDim_eq n m k).trans_le (star_dim_bound n m k)

theorem indexedRows_bound (n m k : ℕ) :
    indexedRows n m k ≤ (2 + 2*n) * (n * ((m+1)^4 * 4 * 3^8) + 1)^k + 2*m := by
  rw [indexedRows_eq,star_rows_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (star_dim_bound n m k)) _

variable {n m k : ℕ} (G : Graph n m) {M : Word m}
    {accept : Finset (Fin n × Star m) → Bool}

def indexedLift (M : Word m) (k : ℕ) (accept : Finset (Fin n × Star m) → Bool) :
    Lift m (indexedDim n m k) (indexedRows n m k) :=
  (Table.fin n).matrix (starTable m) (G.starSpec (G.Screen M)) M k accept

theorem indexed_reindex
    (exactly : ∀ s, s.card ≤ k → (accept s = true ↔ (G.starSpec (G.Screen M)).legal s)) :
    (G.indexedLift M k accept).Reindex (G.system k M) := by
  let build (dec : DecidableEq (Star m)) : Lift m (starDim n m k) (starRows n m k) :=
    @Query.Spec.matrix (Fin n) (Star m) inferInstance dec inferInstance inferInstance m
      (G.starSpec (G.Screen M)) M k
  have eq : G.system k M = (G.starSpec (G.Screen M)).matrix M k :=
    congrArg build (Subsingleton.elim (fun a b => Classical.propDecidable (a = b)) inferInstance)
  rw [eq]
  exact (Table.fin n).matrix_reindex (starTable m) (G.starSpec (G.Screen M)) M exactly

theorem indexed_projects
    (exactly : ∀ s, s.card ≤ k → (accept s = true ↔ (G.starSpec (G.Screen M)).legal s))
    (y : Vec m) :
    (G.indexedLift M k accept).Projects y ↔ (G.system k M).Projects y :=
  (G.indexed_reindex exactly).projects y

end TriangleFree.Graph
