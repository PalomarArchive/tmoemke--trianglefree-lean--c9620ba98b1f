-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnNet

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}
variable {K L : TurnKey n m} {a : Star m}
namespace TurnRule
variable (R : G.TurnRule M)

structure Realizes (K : TurnKey n m) (q : Fin m → Fin n → ℤ) : Prop where
  active : ∀ i v, Odd (G.multAt M (reported K.2) K.1 i v) → q i v = 1 ∨ q i v = -1
  off : ∀ i v, ¬Odd (G.multAt M (reported K.2) K.1 i v) → q i v = 0
  row : ∀ i, ∑ v, q i v = 0
  col : ∀ v, ∑ i, q i v = G.demand M K v
  keeps : ∀ v i j, R.pair K v i j → q j v = -q i v

theorem realize (ok : G.Orientable M K) : ∃ q, R.Realizes K q := by
  obtain ⟨q,active,off,row,col,keeps⟩ := orient_component
    (G.multAt M (reported K.2) K.1) (G.demand M K) (R.pair K)
    (G.multAt_row M (reported K.2) K.1) ok.few ok.net (R.pairs K)
  refine ⟨q,active,off,row,col,fun v i j h => ?_⟩
  have full (e d) (p : R.pair K v e d) : Odd (G.multAt M (reported K.2) K.1 e v) := by
    obtain ⟨mem,hit,ne,_⟩ := R.valid K v e d p
    exact (G.multAt_odd ..).mpr ⟨mem,hit,ne⟩
  exact keeps _ _ _ (full i j h) (full j i ((R.pairs K v).swap h)) h

/-- All readers use the same choice at a given component, including
the arbitrary orientation of a circuit. The seed triangle is absent. -/
noncomputable def direction (K : TurnKey n m) : Fin m → Fin n → ℤ :=
  if h : G.Orientable M K then (R.realize h).choose else 0

theorem directed (ok : G.Orientable M K) : R.Realizes K (R.direction K) := by
  rw [direction,dite_eq_left ok]
  exact (R.realize ok).choose_spec

theorem inactive (h : i ∉ K.1) : R.direction K i v = 0 := by
  by_cases ok : G.Orientable M K
  · exact (R.directed ok).off i v (fun odd => h ((G.multAt_odd ..).mp odd).1)
  rw [direction,dite_eq_right ok]
  rfl

theorem opposite (K : TurnKey n m) (i : Fin m) :
    R.direction K i (G.edge i).1 = -R.direction K i (G.edge i).2 := by
  by_cases ok : G.Orientable M K
  · have eq : ∑ v ∈ ({(G.edge i).1,(G.edge i).2} : Finset _), R.direction K i v =
        ∑ v, R.direction K i v := by
      refine sum_subset (subset_univ _) ?_
      intro v _ miss
      apply (R.directed ok).off
      intro odd
      obtain ⟨_,hit,_⟩ := (G.multAt_odd ..).mp odd
      exact miss (by simpa only [mem_insert,mem_singleton,eq_comm] using hit)
    rw [sum_pair (G.ordered i).ne,(R.directed ok).row] at eq
    exact eq_neg_of_add_eq_zero_left eq
  simp [direction,ok]

theorem component_total (ok : G.Orientable M K) (v : Fin n) :
    ∑ i ∈ K.1, R.direction K i v = G.demand M K v := by
  rw [← (R.directed ok).col]
  exact sum_subset (subset_univ _) (fun _ _ miss => R.inactive miss)

end TurnRule
end TriangleFree.Graph
