-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleChain

@[expose] public section

/-! A density and growth bound for the triangle exploration. -/
namespace TriangleFree.Graph.Visible

open scoped Classical
noncomputable section

variable {α : Type*} {R : α → α → Prop} {A B C : Finset α}

def mass (R : α → α → Prop) (A B : Finset α) :=
  ∑ x ∈ A, (B.filter (R x)).card

def Small (R : α → α → Prop) : Prop :=
  ∀ x (s : Finset α), (∀ y ∈ s, R x y) → s.card ≤ 4

def Joined (R : α → α → Prop) (A D : Finset α) : Prop :=
  ∀ x ∈ D, ∃ U : Finset α, 2 ≤ U.card ∧ U ⊆ A ∧ ∀ y ∈ U, R x y

theorem Joined.mass_le (h : Joined R A B) : 2 * B.card ≤ mass R B A := by
  calc
    _ = ∑ _ ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨U,hu,hA,w⟩ := h x hx
      exact hu.trans (Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨hA hy,w y hy⟩)

theorem Small.mass_le (s : Small R) (A B : Finset α) : mass R A B ≤ 4 * A.card := by
  calc
    _ ≤ ∑ _ ∈ A, 4 :=
      Finset.sum_le_sum fun x _ => s x _ fun y hy => (Finset.mem_filter.mp hy).2
    _ = _ := by simp [Nat.mul_comm]

theorem mass_swap (sym : ∀ x y, R x y → R y x) (A B : Finset α) :
    mass R A B = mass R B A := by
  have eq (x y) : R x y ↔ R y x := ⟨sym x y,sym y x⟩
  have e (x : α) (S : Finset α) : (S.filter (R x)).card = ∑ y ∈ S, if R x y then 1 else 0 := by
    simp
  simp only [mass,e]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [eq x y]

variable [DecidableEq α]

theorem mass_union (R : α → α → Prop) (d : Disjoint A B) (C : Finset α) :
    mass R (A ∪ B) C = mass R A C + mass R B C :=
  Finset.sum_union d

theorem grow_bound (sym : ∀ x y, R x y → R y x) (s : Small R)
    (d : Disjoint A B) (h : Joined R A B)
    (dense : 4 * A.card ≤ mass R A A + 6) :
    4 * (A ∪ B).card ≤ mass R (A ∪ B) (A ∪ B) + 6 ∧ (A ∪ B).card ≤ A.card + 3 := by
  have a : mass R A (A ∪ B) = mass R A A + mass R B A := by
    rw [mass_swap sym A (A ∪ B),mass_union R d]
  have b : mass R B (A ∪ B) = mass R B A + mass R B B := by
    rw [mass_swap sym B (A ∪ B),mass_union R d,mass_swap sym A B]
  have c := s.mass_le A (A ∪ B)
  have f := h.mass_le
  rw [mass_union R d,a,b,Finset.card_union_of_disjoint d]
  omega

end
end TriangleFree.Graph.Visible
