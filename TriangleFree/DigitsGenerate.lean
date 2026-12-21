-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexTable

@[expose] public section

/-! Recursive call count for the bounded-subset generator. This includes
branches which reach the end of the input without producing a subset.
The count concerns the recursion itself. Each successful leaf constructs
one list of length at most the initial budget. -/
namespace TriangleFree.Query.Table

variable {α β : Type}

/-- The two recursive calls and accumulator of `List.sublistsLenAux`,
instrumented to count all invocations including the root. -/
def countedAux : ℕ → List α → (List α → β) → List β → List β × ℕ
  | 0, _, f, r => (f [] :: r, 1)
  | _ + 1, [], _, r => (r, 1)
  | k + 1, a :: l, f, r =>
    let withA := countedAux k l (f ∘ List.cons a) r
    let withoutA := countedAux (k+1) l f withA.1
    (withoutA.1, withA.2 + withoutA.2 + 1)

private theorem next_power (n k : ℕ) :
    (n+1)^k + (n+1)^(k+1) ≤ (n+2)^(k+1) := by
  calc
    _ = (n+1)^k * (n+2) := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [pow_succ (n+2)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem countedAux_spec (k : ℕ) (l : List α) (f : List α → β) (r : List β) :
    (countedAux k l f r).1 = List.sublistsLenAux k l f r ∧
    (countedAux k l f r).2 + 1 ≤ 2 * (l.length + 1)^k := by
  induction l generalizing k f r with
  | nil => cases k <;> simp [countedAux,List.sublistsLenAux]
  | cons a l ih =>
    cases k with
    | zero => simp [countedAux,List.sublistsLenAux]
    | succ k =>
      obtain ⟨eq,h⟩ := ih k (f ∘ List.cons a) r
      obtain ⟨eq',g⟩ := ih (k+1) f (countedAux k l (f ∘ List.cons a) r).1
      rw [countedAux,List.sublistsLenAux]
      constructor
      · exact eq'.trans (congrArg (List.sublistsLenAux (k+1) l f) eq)
      rw [List.length_cons, show l.length + 1 + 1 = l.length + 2 from rfl]
      have := next_power l.length k
      dsimp only
      omega

variable [DecidableEq α]

/-- Collect the same layers as `bounded`, keeping the visit count. -/
def countedBounded (X : Table α) (k : ℕ) : List (Finset α) × ℕ :=
  let layers := (List.range (k+1)).map fun r => countedAux r X.entries id []
  (layers.flatMap fun p => p.1.map List.toFinset, (layers.map Prod.snd).sum)

theorem countedBounded_spec (X : Table α) (k : ℕ) :
    (X.countedBounded k).1 = X.bounded k ∧
    (X.countedBounded k).2 ≤ 2 * (k+1) * (X.entries.length + 1)^k := by
  have eq (r : ℕ) : (countedAux r X.entries id []).1 = List.sublistsLen r X.entries :=
    (countedAux_spec _ _ _ _).1
  constructor
  · simp only [countedBounded,List.flatMap_map,eq,bounded]
    rfl
  simp only [countedBounded,List.map_map,Function.comp_def]
  have h (r : ℕ) (hr : r ∈ List.range (k+1)) :
      (countedAux r X.entries id []).2 ≤ 2 * (X.entries.length + 1)^k := by
    have le : r ≤ k := Nat.le_of_lt_succ (List.mem_range.mp hr)
    refine (Nat.le_succ _).trans ((countedAux_spec _ _ _ _).2.trans ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le)
  apply (List.sum_le_sum h).trans
  rw [List.map_const', List.sum_replicate_nat, List.length_range]
  exact le_of_eq (by ring)

end TriangleFree.Query.Table
