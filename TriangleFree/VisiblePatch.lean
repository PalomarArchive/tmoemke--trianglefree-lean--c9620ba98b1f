-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleRead

@[expose] public section

namespace TriangleFree.Graph.Visible

variable {α : Type*} {P Q : α → α → Bool} {p : ℕ → α}

def Scope (p : ℕ → α) (x y : α) (i j : ℕ) : Prop :=
  2 ≤ i ∧ i < j ∧ j ≤ 11 ∧ j ≤ i+2 ∧ ((x = p i ∧ y = p j) ∨ (y = p i ∧ x = p j))

def Active (p : ℕ → α) (x y : α) : Prop := ∃ i j, Scope p x y i j

theorem scope_symm {x y : α} {i j : ℕ} (h : Scope p x y i j) :
    Scope p y x i j := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.symm⟩

theorem active_symm {x y : α} (h : Active p x y) : Active p y x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,scope_symm e⟩

def shade (u : ℕ → State) (i j : ℕ) := if j = i+1 then (u (i-1)).b else (u i).a

noncomputable def patch (P : α → α → Bool) (p : ℕ → α) (u : ℕ → State) (x y : α) : Bool := by
  classical
  exact if h : Active p x y then shade u h.choose h.choose_spec.choose else P x y

theorem patch_off (P : α → α → Bool) (u : ℕ → State) {x y : α} (h : ¬Active p x y) :
    patch P p u x y = P x y := by simp [patch,h]

namespace Track
variable (T : Track (Union P Q) p)
include T

theorem scope_order {i j a b : ℕ} (ij : i < j) (jb : j < 14)
    (h : Scope p (p i) (p j) a b) : i = a ∧ j = b := by
  obtain ⟨_,ab,hb,_,h⟩ := h
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨T.inj _ _ (by omega) (by omega) x,T.inj _ _ jb (by omega) y⟩
  have := T.inj _ _ jb (by omega) x
  have := T.inj _ _ (by omega) (by omega) y
  omega

theorem scope_eq {x y : α} {i j a b : ℕ} (h : Scope p x y i j) (g : Scope p x y a b) :
    i = a ∧ j = b := by
  obtain ⟨_,ij,bj,_,h⟩ := h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact T.scope_order ij (by omega) g
  · exact T.scope_order ij (by omega) (scope_symm g)

theorem patch_on (R : α → α → Bool) (u : ℕ → State) {x y : α} {i j : ℕ}
    (h : Scope p x y i j) : patch R p u x y = shade u i j := by
  have k : Active p x y := ⟨i,j,h⟩
  rw [patch,dite_eq_left k]
  obtain ⟨e,f⟩ := T.scope_eq k.choose_spec.choose_spec h
  exact congrArg₂ (shade u) e f

theorem patch_sym (u : ℕ → State) (sym : ∀ x y, P x y = P y x) (x y : α) :
    patch P p u x y = patch P p u y x := by
  by_cases h : Active p x y
  · obtain ⟨i,j,s⟩ := h
    rw [T.patch_on _ _ s,T.patch_on _ _ (scope_symm s)]
  rw [patch_off _ _ h,patch_off _ _ (mt active_symm h),sym]

theorem inactive {i j : ℕ} (ij : i < j) (jb : j < 14)
    (h : i < 2 ∨ 11 < j) : ¬ Active p (p i) (p j) := by
  rintro ⟨a,b,e⟩
  obtain ⟨rfl,rfl⟩ := T.scope_order ij jb e
  have := e.1
  have := e.2.2.1
  omega

end Track
end TriangleFree.Graph.Visible
