-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RoundNext
public import TriangleFree.Expanded
public import TriangleFree.SecondCycle

@[expose] public section

/-!
Reading the visits of a closed cycle. Two turns at the same center
belong to one turn component, regardless of how many ones occur
there. Component distinctness therefore suffices for a legal round.
-/
namespace TriangleFree.Search

variable {P : Type*} {R : P → P → Prop} {b : P ⊕ P → Bool}

namespace Layout
variable (L : Layout P)

theorem turn_symm (b : P ⊕ P → Bool) (sym : ∀ p q, R p q → R q p)
    (u v : P ⊕ P) : L.turn R b u v → L.turn R b v u := by
  rcases u with p | p <;> rcases v with q | q
  · exact sym p q
  · exact False.elim
  · exact False.elim
  rintro ⟨g,hg,hp,hq,ne⟩
  exact ⟨g,hg,hq,hp,ne.symm⟩

theorem turn_ne (b : P ⊕ P → Bool) (ne : ∀ p q, R p q → p ≠ q)
    (u v : P ⊕ P) : L.turn R b u v → u ≠ v := by
  rintro e rfl
  rcases u with p | p
  · exact ne p p e rfl
  obtain ⟨_,_,_,_,diff⟩ := e
  exact diff rfl

end Layout

variable {L : Layout P} {a : P ⊕ P}

theorem ClosedCycle.round (c : ClosedCycle L.mate (L.turn R b) b a) :
    ∃ T : L.Round c.k, T.C = c.C := by
  have classify (i : Fin c.k) : ∃ t : Option (Finset P),
      (t = none → ∃ p q, c.C.left i = .inl p ∧ c.C.right i = .inl q) ∧
      ∀ g, t = some g → g ∈ L.groups ∧ ∃ p ∈ g, ∃ q ∈ g,
        c.C.left i = .inr p ∧ c.C.right i = .inr q := by
    have e := c.turns i
    cases l : c.C.left i <;> cases r : c.C.right i <;> rw [l,r] at e
    · exact ⟨none, fun _ => ⟨_,_,rfl,rfl⟩,by simp⟩
    · exact False.elim e
    · exact False.elim e
    obtain ⟨g,hg,hp,hq,_⟩ := e
    exact ⟨some g,by simp,fun _ h => Option.some.inj h ▸ ⟨hg,_,hp,_,hq,rfl,rfl⟩⟩
  choose v real center using classify
  refine ⟨⟨c.C,v,real,center,?_⟩,rfl⟩
  intro i j g hi hj
  obtain ⟨mem,p,hp,q,hq,l,r⟩ := center i g hi
  obtain ⟨_,s,hs,_,_,l',_⟩ := center j g hj
  apply c.distinct
  rw [l,l']
  by_cases eq : b (.inr p) = b (.inr s)
  · have e := c.turns i
    rw [l,r] at e
    obtain ⟨_,_,_,_,diff⟩ := id e
    refine .trans _ (.inr q) _ (.rel _ _ e) (.rel _ _ ?_)
    exact ⟨g,mem,hq,hs,fun h => diff (eq.trans h.symm)⟩
  exact .rel _ _ ⟨g,mem,hp,hs,eq⟩

end TriangleFree.Search
