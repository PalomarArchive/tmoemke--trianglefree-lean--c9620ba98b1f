-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CountedScan

@[expose] public section

namespace TriangleFree
namespace Counted
variable {m : ℕ} {S : Finset (Word m)} {solve : Solver m} {M : Word m} {w : Vec m}

def untilFixed (solve : Solver m) :
    ℕ → Vector Bool m → List (Call m) → Vector Bool m × List (Call m)
  | 0, x, log => (x, log)
  | k+1, x, log =>
      let r := update solve x log
      if r.1 = x then (x, r.2) else untilFixed solve k r.1 r.2

private theorem update_mem (ok : Valid S w solve) {x : Vector Bool m} (hx : x.get ∈ S) :
    (TriangleFree.update solve x).get ∈ S := by
  obtain ⟨_,exactK,hr⟩ := ok _ hx
  rw [TriangleFree.update, read_next]
  rcases advance_spec hx exactK hr with ⟨eq,_⟩ | step
  · rwa [eq]
  exact step.1

theorem untilFixed_spec (solve : Solver m) (k : ℕ) (x : Vector Bool m)
    (log : List (Call m)) :
    let r := untilFixed solve k x log
    r.1 = TriangleFree.untilFixed solve k x ∧ r.2.length ≤ log.length + (m+1)*k ∧
      ∀ {S w}, Valid S w solve → x.get ∈ S →
        (∀ c ∈ log, c.Legal S solve) → ∀ c ∈ r.2, c.Legal S solve := by
  induction k generalizing x log with
  | zero => exact ⟨rfl,by simp [untilFixed],fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨eq,len,mem⟩ := update_spec solve x log
    rw [untilFixed,TriangleFree.untilFixed]
    by_cases fixed : TriangleFree.update solve x = x
    · simp only [eq,ite_eq_left fixed]
      refine ⟨trivial,?_,fun _ hx prev => mem _ hx prev⟩
      rw [Nat.mul_succ]
      omega
    simp only [eq,ite_eq_right fixed]
    obtain ⟨res,bound,legal⟩ := ih (TriangleFree.update solve x) (update solve x log).2
    refine ⟨res,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    intro S w ok hx prev
    exact legal ok (update_mem ok hx) (mem _ hx prev)

/-- The original output word and the complete list of requests, in execution order. -/
def optimize (solve : Solver m) (start : Word m) (k : ℕ) : Word m × List (Call m) :=
  let r := untilFixed solve k (Vector.ofFn start) []
  (r.1.get, r.2.reverse)

theorem optimize_eq (solve : Solver m) (start : Word m) (k : ℕ) :
    (optimize solve start k).1 = TriangleFree.optimize solve start k :=
  congrArg Vector.get (untilFixed_spec solve k (Vector.ofFn start) []).1

theorem optimize_bound (solve : Solver m) (start : Word m) (k : ℕ) :
    (optimize solve start k).2.length ≤ (m+1)*k := by
  simpa only [optimize,List.length_reverse,List.length_nil,zero_add]
    using (untilFixed_spec solve k (Vector.ofFn start) []).2.1

theorem optimize_legal (ok : Valid S w solve) (start : M ∈ S) (k : ℕ) :
    ∀ c ∈ (optimize solve M k).2, c.Legal S solve := by
  simp only [optimize,List.mem_reverse]
  exact (untilFixed_spec solve k (Vector.ofFn M) []).2.2 ok
    (by rwa [read_word]) (by simp)

end Counted
end TriangleFree
