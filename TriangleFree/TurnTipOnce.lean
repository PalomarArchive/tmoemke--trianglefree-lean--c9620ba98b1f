-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBase

@[expose] public section

/-! Choose just one covering turn per triangle. In particular two
different corners cannot be blocked by redundant turns of the same
previous triangle. -/
namespace TriangleFree.Turn

open Finset
variable {α : Type} [DecidableEq α] {P : Paint α} {F : Family α}

theorem Cover.once {D : Family α} (proper : Proper P F) (h : Cover P D) (sub : D ⊆ F) :
    ∃ r, Uses P D r ∧ (∀ A ∈ D, Hits r A) ∧
      ∀ a b c, r a b c → ¬r b a c := by
  obtain ⟨r,u,c⟩ := h
  let R : Plan α := fun x y z => r x y z ∧ ∀ g : Hits r {x,y,z}, g.choose = x
  refine ⟨R,⟨fun x => ?_,fun x y z e => u.good x y z e.1⟩,?_,?_⟩
  · refine ⟨?_,fun h => (u.pairs x).free h.1,fun t s => (u.pairs x).unique t.1 s.1⟩
    intro y z h
    refine ⟨(u.pairs x).swap h.1,?_⟩
    rw [pair_comm z y]
    exact h.2
  · intro A a
    let g := c A a
    obtain ⟨y,z,e,f⟩ := g.choose_spec
    refine ⟨g.choose,y,z,e,f,?_⟩
    rw [← e]
    exact fun _ => rfl
  · intro a b d i j
    have e := i.2
    rw [insert_comm a b] at e
    have q := c _ (u.good b a d j.1).1
    have eq := (e q).symm.trans (j.2 q)
    exact (proper.triple (sub (u.good a b d i.1).1)).1 eq

end TriangleFree.Turn
