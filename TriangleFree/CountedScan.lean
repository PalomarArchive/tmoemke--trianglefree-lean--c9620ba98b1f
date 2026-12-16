-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FixedBudget

@[expose] public section

namespace TriangleFree
namespace Counted
variable {m : ℕ} {S : Finset (Word m)} {solve : Solver m}

/-- Inputs of individual LP calls. For a face test the value is the
actual normalized optimum returned at the same incumbent. -/
inductive Call (m : ℕ) where
  | sectionLP (M : Word m)
  | faceLP (M : Word m) (v : ℚ) (Z : Finset (Fin m))

def Call.Legal (S : Finset (Word m)) (solve : Solver m) : Call m → Prop
  | .sectionLP M => M ∈ S
  | .faceLP M v _ => M ∈ S ∧ 0 < v ∧ ∃ ask, solve M = some (v, ask)

/-- Append to a reversed trace in constant time at each feasibility query. -/
def scan (M : Word m) (v : ℚ) (ask : Finset (Fin m) → Bool) :
    List (Fin m) → Finset (Fin m) → List (Call m) → Finset (Fin m) × List (Call m)
  | [], Z, log => (Z, log)
  | i :: is, Z, log =>
      let trial := insert i Z
      scan M v ask is (if ask trial then trial else Z) (.faceLP M v trial :: log)

theorem scan_spec (M : Word m) (v : ℚ) (ask : Finset (Fin m) → Bool)
    (xs : List (Fin m)) (Z : Finset (Fin m)) (log : List (Call m)) :
    let r := scan M v ask xs Z log
    r.1 = TriangleFree.scan ask xs Z ∧ r.2.length = log.length + xs.length ∧
      ∀ c ∈ r.2, c ∈ log ∨ ∃ A, c = .faceLP M v A := by
  induction xs generalizing Z log with
  | nil => exact ⟨rfl,rfl,fun _ h => Or.inl h⟩
  | cons i xs ih =>
    rw [scan, TriangleFree.scan]
    obtain ⟨eq,len,mem⟩ := ih (if ask (insert i Z) then insert i Z else Z)
      (.faceLP M v (insert i Z) :: log)
    refine ⟨eq,?_,?_⟩
    · simp only [List.length_cons] at len ⊢
      omega
    intro c hc
    rcases mem c hc with prev | face
    · rcases List.mem_cons.mp prev with rfl | old
      · exact Or.inr ⟨_,rfl⟩
      exact Or.inl old
    exact Or.inr face

def next (M : Word m) (log : List (Call m)) : Reply m → Vector Bool m × List (Call m)
  | none => (Vector.ofFn M, log)
  | some (v, ask) =>
      if 0 < v then
        let r := scan M v ask (List.finRange m) ∅ log
        (Vector.ofFn (flipOutside M r.1), r.2)
      else (Vector.ofFn M, log)

def update (solve : Solver m) (x : Vector Bool m) (log : List (Call m)) :
    Vector Bool m × List (Call m) :=
  next x.get (.sectionLP x.get :: log) (solve x.get)

theorem update_spec (solve : Solver m) (x : Vector Bool m) (log : List (Call m)) :
    let r := update solve x log
    r.1 = TriangleFree.update solve x ∧ r.2.length ≤ log.length + (m+1) ∧
      ∀ S : Finset (Word m), x.get ∈ S →
        (∀ c ∈ log, c.Legal S solve) → ∀ c ∈ r.2, c.Legal S solve := by
  have added (S : Finset (Word m)) (hx : x.get ∈ S)
      (prev : ∀ c ∈ log, c.Legal S solve) :
      ∀ c ∈ (.sectionLP x.get :: log), c.Legal S solve := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | old
    · exact hx
    exact prev c old
  unfold update TriangleFree.update
  rcases hs : solve x.get with _ | ⟨v,ask⟩
  · exact ⟨rfl, by simp [next], added⟩
  by_cases hv : 0 < v
  · obtain ⟨eq,len,mem⟩ := scan_spec x.get v ask (List.finRange m) ∅ (.sectionLP x.get :: log)
    simp only [next,nextState,ite_eq_left hv]
    refine ⟨by rw [eq],?_,?_⟩
    · simp only [List.length_cons,List.length_finRange] at len
      omega
    intro S hx prev c hc
    rcases mem c hc with old | ⟨A,rfl⟩
    · exact added S hx prev c old
    exact ⟨hx,hv,ask,hs⟩
  simp only [next,nextState,ite_eq_right hv]
  exact ⟨trivial, by simp, added⟩

end Counted
end TriangleFree
