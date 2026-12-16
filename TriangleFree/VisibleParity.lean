-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleDeficit

@[expose] public section

namespace TriangleFree.Graph.Visible

open scoped Classical
noncomputable section

variable {α : Type*} [LinearOrder α]

def edges (R : α → α → Prop) (S : Finset α) :=
  mass (fun x y => x < y ∧ R x y) S S

theorem handshake {R : α → α → Prop} (sym : ∀ x y, R x y → R y x)
    (irr : ∀ x, ¬ R x x) (S : Finset α) : mass R S S = 2 * edges R S := by
  let L (x y) := x < y ∧ R x y
  let U (x y) := L y x
  have E : mass L S S = mass U S S := by
    have e (T : α → Prop) : (S.filter T).card = ∑ y ∈ S, if T y then 1 else 0 := by simp
    simp only [mass,e]
    rw [Finset.sum_comm]
  rw [edges,two_mul]
  change mass R S S = mass L S S + mass L S S
  rw [show mass L S S + mass L S S = mass L S S + mass U S S from congrArg (mass L S S + ·) E]
  rw [mass,mass,mass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  let FL := @Finset.filter α (L x) (fun _ => Classical.propDecidable _) S
  let FU := @Finset.filter α (U x) (fun _ => Classical.propDecidable _) S
  have eq : S.filter (R x) = FL ∪ FU := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_union,FL,FU,L,U]
    constructor
    · rintro ⟨a,b⟩
      rcases lt_trichotomy x y with h|rfl|h
      · exact .inl ⟨a,h,b⟩
      · exact (irr x b).elim
      · exact .inr ⟨a,h,sym _ _ b⟩
    · rintro (⟨a,_,b⟩|⟨a,_,b⟩)
      · exact ⟨a,b⟩
      · exact ⟨a,sym _ _ b⟩
  rw [eq]
  refine Finset.card_union_of_disjoint (s := FL) (t := FU) ?_
  apply Finset.disjoint_left.mpr
  intro y a b
  simp only [FL,FU,Finset.mem_filter,L,U] at a b
  exact a.2.1.asymm b.2.1

def oddVerts (P Q : α → α → Bool) (R : α → α → Prop) (S : Finset α) :=
  S.filter (fun x => multi P Q R S x % 2 = 1)

variable [Fintype α] {P Q : α → α → Bool} {R : α → α → Prop} {S : Finset α}

theorem odd_bound (A : Good P) (B : Good Q) (inc : ∀ x y, R x y → Union P Q x y)
    (dense : 4 * S.card ≤ mass R S S + 6) (sym : ∀ x y, R x y → R y x)
    (irr : ∀ x, ¬R x x) :
    (oddVerts P Q R S).card % 2 = 0 ∧
      (oddVerts P Q R S).card + 2 * edges (common P Q R) S ≤ 6 := by
  have h := deficit_bound A B inc dense
  have E : mass (common P Q R) S S = 2 * edges (common P Q R) S := by
    apply handshake
    · rintro x y ⟨e,f,g⟩
      exact ⟨sym x y e,(A.sym _ _).trans f,(B.sym _ _).trans g⟩
    · exact fun x k => irr x k.1
  rw [E] at h
  have l : (oddVerts P Q R S).card = ∑ x ∈ S, multi P Q R S x % 2 := by
    calc
      _ = ∑ x ∈ S, if multi P Q R S x % 2 = 1 then 1 else 0 := by simp [oddVerts]
      _ = _ := Finset.sum_congr rfl fun x _ => by split <;> omega
  rw [l]
  constructor
  · have t := total_multi inc S
    rw [handshake sym irr S,E] at t
    have f : ∑ x ∈ S, multi P Q R S x = (∑ x ∈ S, multi P Q R S x % 2) +
        2 * ∑ x ∈ S, multi P Q R S x / 2 := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by omega
    omega
  · have e : (∑ x ∈ S, multi P Q R S x % 2) ≤ ∑ x ∈ S, (4 - multi P Q R S x) :=
      Finset.sum_le_sum fun x _ => by have := multi_bound A B R S x; omega
    omega

end
end TriangleFree.Graph.Visible
