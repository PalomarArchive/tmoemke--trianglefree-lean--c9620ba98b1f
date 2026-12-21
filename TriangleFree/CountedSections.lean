-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CountedRun

@[expose] public section

namespace TriangleFree
namespace Counted
variable {m : ℕ}

def Call.sectionCount : Call m → ℕ
  | .sectionLP _ => 1
  | .faceLP _ _ _ => 0

def sections (log : List (Call m)) := (log.map Call.sectionCount).sum

theorem scan_sections (M : Word m) (v : ℚ) (ask : Finset (Fin m) → Bool)
    (xs : List (Fin m)) (Z : Finset (Fin m)) (log : List (Call m)) :
    sections (scan M v ask xs Z log).2 = sections log := by
  induction xs generalizing Z log with
  | nil => rfl
  | cons i xs ih =>
    rw [scan,ih]
    simp [sections,Call.sectionCount]

theorem update_sections (solve : Solver m) (x : Vector Bool m) (log : List (Call m)) :
    sections (update solve x log).2 = 1 + sections log := by
  unfold update
  rcases solve x.get with _ | ⟨v,ask⟩
  · rfl
  rw [next]
  split
  · exact scan_sections x.get v ask (List.finRange m) ∅ (.sectionLP x.get :: log)
  rfl

theorem untilFixed_sections (solve : Solver m) (k : ℕ) (x : Vector Bool m)
    (log : List (Call m)) :
    sections (untilFixed solve k x log).2 ≤ k + sections log := by
  induction k generalizing x log with
  | zero => simp [untilFixed]
  | succ k ih =>
    rw [untilFixed]
    dsimp only
    split
    · simp only [update_sections]
      omega
    refine (ih _ _).trans ?_
    rw [update_sections]
    omega

/-- Only one LP per round can return more than one bit. -/
theorem optimize_sections (solve : Solver m) (M : Word m) (k : ℕ) :
    sections (optimize solve M k).2 ≤ k := by
  simpa only [sections,optimize,List.map_reverse,List.sum_reverse,List.map_nil,
    List.sum_nil,add_zero] using untilFixed_sections solve k (Vector.ofFn M) []

end Counted
end TriangleFree
