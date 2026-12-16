-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexWork

@[expose] public section

/-! Eager matrix construction. Each block is stored as a vector of vectors.
The cells of a row share its single list of contributions. Reading a finished
coordinate uses the two array indices. -/
namespace TriangleFree
namespace Query.Table

variable {n m : ℕ}

def pack {α : Type} (xs : List α) (h : xs.length = n) : Vector α n :=
  ⟨xs.toArray,by simpa using h⟩

def cache (rows : List (List ℚ)) (h : rows.length = n ∧ ∀ l ∈ rows, l.length = m) :
    Vector (Vector ℚ m) n :=
  pack (rows.pmap (fun l (hl : l.length = m) => pack l hl) h.2)
    (by rw [List.length_pmap]; exact h.1)

theorem shape {f : Fin n → Vec m} {rows : List (List ℚ)}
    (he : rows = List.ofFn fun i => List.ofFn (f i)) :
    rows.length = n ∧ ∀ l ∈ rows, l.length = m := by
  subst rows
  simp

theorem cache_eq {f : Fin n → Vec m} {rows : List (List ℚ)}
    (he : rows = List.ofFn fun i => List.ofFn (f i)) :
    (fun i j => ((cache rows (shape he)).get i).get j) = f := by
  subst rows
  funext i j
  simp [cache,pack,Vector.get]
  rfl

variable {V A : Type} [DecidableEq V] [DecidableEq A]
    (X : Table V) (Y : Table A) (D : Spec V A m) (M : Word m)
    (k : ℕ) (accept : Finset (V × A) → Bool)

def materializeEdge (X : Table V) (Y : Table A) (k m : ℕ) : List (List ℚ) :=
  (X.rows Y k m).entries.map fun r => List.ofFn (edge r)

theorem materializeEdge_eq :
    X.materializeEdge Y k m =
      List.ofFn (fun i => List.ofFn ((X.matrix Y D M k accept).edgeRow i)) := by
  conv_lhs => rw [materializeEdge,← List.ofFn_get (X.rows Y k m).entries,List.map_ofFn]
  rfl

def cachedMatrix :
    Lift m (X.columns Y k).entries.length (X.rows Y k m).entries.length :=
  let edges := cache (X.materializeEdge Y k m) (shape (X.materializeEdge_eq Y D M k accept))
  let aux := cache (X.materialize Y D M k accept) (shape (X.materialize_eq Y D M k accept))
  ⟨fun i j => (edges.get i).get j,fun i j => (aux.get i).get j⟩

theorem cachedMatrix_eq :
    X.cachedMatrix Y D M k accept = X.matrix Y D M k accept := by
  unfold cachedMatrix
  exact congrArg₂ Lift.mk (cache_eq (X.materializeEdge_eq Y D M k accept))
    (cache_eq (X.materialize_eq Y D M k accept))

end Query.Table

namespace Graph
open Query
set_option synthInstance.maxSize 1024
variable {n m : ℕ} (G : Graph n m)

def tabulatedLift (M : Word m) (k : ℕ) (accept : Finset (Fin n × Star m) → Bool) :
    Lift m (indexedDim n m k) (indexedRows n m k) :=
  (Table.fin n).cachedMatrix (starTable m) (G.starSpec (G.Screen M)) M k accept

theorem tabulatedLift_eq (M : Word m) (k : ℕ) (accept : Finset (Fin n × Star m) → Bool) :
    G.tabulatedLift M k accept = G.indexedLift M k accept :=
  (Table.fin n).cachedMatrix_eq (starTable m) (G.starSpec (G.Screen M)) M k accept

end Graph
end TriangleFree
