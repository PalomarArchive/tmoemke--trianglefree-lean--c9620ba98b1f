-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnMotion

@[expose] public section

namespace TriangleFree.Graph
open Visible Finset Query Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {M N : Word m} {v u : Fin n} {i j : Fin m}
    {s x y z : Transcript n m} {A U V : Finset (Fin n)}
variable {K L : TurnKey n m} {a : Star m}
namespace TurnRule
variable (R : G.TurnRule M)

/-- Whenever all endpoints of a changed edge are among distinct
queried sites, precisely one of those sites carries each sign. -/
theorem one_end {d : ℕ} (u : Fin d → Fin n) (inj : Function.Injective u)
    (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (see : ∀ a, u a ∈ G.centers M (reported x) U V)
    (left : ∃ a, u a = (G.edge i).1) (right : ∃ b, u b = (G.edge i).2)
    (ne : M i ≠ reported x i) {t : ℤ} (unit : t = 1 ∨ t = -1) :
    ∃! a, R.signs x (u a) false (Fin.castAdd 2 i) = t := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  have pos := (R.size c ok (see a) false (Fin.castAdd 2 i)).1
    ((G.star_changed (c.coherence ok) c.legal (answer_mem (c.queried (see a))) M i).mpr
      ⟨Or.inl ha.symm,ne⟩)
  have opp := R.signs_edge (i := i) ok c c (ha ▸ see a) (hb ▸ see b) false
  rw [← ha,← hb] at opp
  have ends (w) (h : R.signs x (u w) false (Fin.castAdd 2 i) = t) : w = a ∨ w = b := by
    have ch := (G.star_changed (c.coherence ok) c.legal (answer_mem (c.queried (see w))) M i).mp
      (fun e => by have := (R.size c ok (see w) false (Fin.castAdd 2 i)).2 e; omega)
    rcases ch.1 with h|h
    · exact Or.inl (inj (h.symm.trans ha.symm))
    exact Or.inr (inj (h.symm.trans hb.symm))
  by_cases hit : R.signs x (u a) false (Fin.castAdd 2 i) = t
  · refine ⟨a,hit,?_⟩
    intro w h
    rcases ends w h with rfl|rfl <;> first | rfl | omega
  refine ⟨b,by omega,?_⟩
  intro w h
  rcases ends w h with rfl|rfl <;> first | rfl | omega

end TurnRule
end TriangleFree.Graph
