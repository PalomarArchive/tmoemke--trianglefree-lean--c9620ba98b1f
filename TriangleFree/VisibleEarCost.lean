-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleEarWheel

@[expose] public section

/-! Charge each vertex its simple degree deficit less the unit reserved
for odd parity. A common edge charges both its endpoints. -/
namespace TriangleFree.Graph.Visible

open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α]
  {R : α → α → Prop} {P Q : α → α → Bool} {S : Finset α}

def cost (P Q : α → α → Bool) (R : α → α → Prop) (S : Finset α) (x : α) : ℕ :=
  4 - ((S.filter (R x)).card + multi P Q R S x % 2)

theorem cost_at (a : Good P) (b : Good Q) (inc : ∀ x y, R x y → Union P Q x y)
    (S : Finset α) (x : α) :
    cost P Q R S x + (S.filter (R x)).card + multi P Q R S x % 2 = 4 ∧
    (S.filter (common P Q R x)).card ≤ cost P Q R S x ∧
    ((S.filter (R x)).card ≤ 2 → cost P Q R S x = 1 →
      1 ≤ (S.filter (common P Q R x)).card) := by
  have e := count_identity inc S x
  have u := multi_bound a b R S x
  unfold cost
  omega

theorem cost_sum (a : Good P) (b : Good Q) (inc : ∀ x y, R x y → Union P Q x y)
    (S : Finset α) :
    (∑ x ∈ S, cost P Q R S x) + mass R S S + (oddVerts P Q R S).card = 4 * S.card := by
  have l : (oddVerts P Q R S).card = ∑ x ∈ S, multi P Q R S x % 2 := by
    calc
      _ = ∑ x ∈ S, if multi P Q R S x % 2 = 1 then 1 else 0 := by simp [oddVerts]
      _ = _ := Finset.sum_congr rfl fun x _ => by split <;> omega
  rw [l,mass,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ S, 4 :=
      Finset.sum_congr rfl fun x _ => (cost_at a b inc S x).1
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype α] in
theorem cost_pos (x : α) (d : (S.filter (R x)).card ≤ 2) :
    0 < cost P Q R S x := by unfold cost; omega

variable {A : Finset α}

variable [DecidableEq α]

theorem cost_seed (a : Good P) (b : Good Q) (inc : ∀ x y, Link R A x y → Union P Q x y)
    (x : α) (hx : x ∈ component R A)
    (d : ((component R A).filter (Link R A x)).card ≤ 2) :
    ∃ B, Reach R A B ∧ 2 ≤ ∑ y ∈ B, cost P Q (Link R A) (component R A) y := by
  let S := component R A
  let L := Link R A
  let f := cost P Q L S
  have pos : 0 < f x := cost_pos x d
  by_cases e : 2 ≤ f x
  · obtain ⟨B,h,bx⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨B,h,e.trans (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) bx)⟩
  have c := (cost_at a b inc S x).2.2 d (show f x = 1 by omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp c
  obtain ⟨sy,⟨ne,B,h,xb,yb⟩,p,q⟩ := Finset.mem_filter.mp hy
  have u : common P Q L y x :=
    ⟨⟨ne.symm,B,h,yb,xb⟩,(a.sym _ _).trans p,(b.sym _ _).trans q⟩
  have v : 0 < (S.filter (common P Q L y)).card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,u⟩⟩
  have w : 0 < f y := v.trans_le (cost_at a b inc S y).2.1
  refine ⟨B,h,?_⟩
  have sub : ({x,y} : Finset α) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have z : ∑ i ∈ ({x,y} : Finset α), f i ≤ ∑ i ∈ B, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  rw [Finset.sum_pair ne] at z
  exact le_trans (show 2 ≤ f x + f y by omega) z

theorem no_sparse (a : Good P) (b : Good Q) (inc : ∀ x y, Link R A x y → Union P Q x y)
    (t : Tri R A) (four : 4 ≤ (oddVerts P Q (Link R A) (component R A)).card)
    (tight : mass (Link R A) (component R A) (component R A) + 6 = 4 * (component R A).card) :
    False := by
  let S := component R A
  let L := Link R A
  let f := cost P Q L S
  have size : 4 ≤ S.card := four.trans (Finset.card_le_card (Finset.filter_subset _ _))
  obtain ⟨x,hx,_,dx⟩ := last_ear tight size t.refl
  obtain ⟨B,h,rich⟩ := cost_seed a b inc x hx dx
  obtain ⟨y,hy,ny,dy⟩ := last_ear tight size h
  have z : ∑ i ∈ insert y B, f i ≤ ∑ i ∈ S, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hy h.sub)
      fun _ _ _ => Nat.zero_le _
  rw [Finset.sum_insert ny] at z
  have p : 0 < f y := cost_pos y dy
  have e : (∑ i ∈ S, f i) + mass L S S + (oddVerts P Q L S).card = 4 * S.card :=
    cost_sum a b inc S
  change 2 ≤ ∑ i ∈ B, f i at rich
  change mass L S S + 6 = 4 * S.card at tight
  change 4 ≤ (oddVerts P Q L S).card at four
  omega

end
end TriangleFree.Graph.Visible
