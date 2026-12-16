-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleMass
public import TriangleFree.VisibleReach

@[expose] public section

namespace TriangleFree.Graph.Visible

open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {A : Finset α}

def Link (R : α → α → Prop) (A : Finset α) (x y : α) : Prop :=
  x ≠ y ∧ ∃ B, Reach R A B ∧ x ∈ B ∧ y ∈ B

theorem link_sym (R : α → α → Prop) (A : Finset α) (x y : α) :
    Link R A x y → Link R A y x := by
  rintro ⟨d,B,h,a,b⟩
  exact ⟨d.symm,B,h,b,a⟩

theorem link_sub {x y : α} (e : Link R A x y) : R x y := by
  obtain ⟨d,B,h,a,b⟩ := e
  exact h.end_tri.sub a b d

theorem link_small (s : Small R) (A : Finset α) : Small (Link R A) :=
  fun x S h => s x S fun y hy => link_sub (h y hy)

variable [Fintype α]

def layer (R : α → α → Prop) (A : Finset α) (k : ℕ) :=
  Finset.univ.filter fun x => ∃ j ≤ k, ∃ B T, Route R A B j T ∧ x ∈ B

def component (R : α → α → Prop) (A : Finset α) :=
  Finset.univ.filter fun x => ∃ B, Reach R A B ∧ x ∈ B

theorem mem_layer {x : α} {k : ℕ} : x ∈ layer R A k ↔
    ∃ j ≤ k, ∃ B T, Route R A B j T ∧ x ∈ B := by simp [layer]

theorem layer_start (h : Tri R A) : layer R A 0 = A := by
  ext x
  rw [mem_layer]
  constructor
  · rintro ⟨j,hj,B,T,t,b⟩
    have := Nat.eq_zero_of_le_zero hj
    subst j
    rw [← t.src,t.dst]
    exact b
  · exact fun a => ⟨0,le_rfl,A,fun _ => A,⟨rfl,rfl,fun _ _ => h,fun _ l =>
      (Nat.not_lt_zero _ l).elim⟩,a⟩

theorem layer_grows (R : α → α → Prop) (A : Finset α) (k : ℕ) :
    layer R A k ⊆ layer R A (k+1) := by
  intro x hx
  obtain ⟨j,hj,B,T,t,b⟩ := mem_layer.mp hx
  exact mem_layer.mpr ⟨j,by omega,B,T,t,b⟩

theorem new_links (R : α → α → Prop) (A : Finset α) (k : ℕ) :
    Joined (Link R A) (layer R A k) (layer R A (k+1) \ layer R A k) := by
  intro x h
  obtain ⟨hx,ex⟩ := Finset.mem_sdiff.mp h
  obtain ⟨j,hj,B,T,t,b⟩ := mem_layer.mp hx
  have j_eq : j = k+1 := by
    by_contra g
    exact ex (mem_layer.mpr ⟨j,by omega,B,T,t,b⟩)
  subst j
  have inside : T k ∩ T (k+1) ⊆ layer R A k := by
    intro y hy
    exact mem_layer.mpr ⟨k,le_rfl,T k,T,t.truncate k (by omega),(Finset.mem_inter.mp hy).1⟩
  refine ⟨_,t.next k (by omega),inside,fun y hy => ?_⟩
  have ne : x ≠ y := by rintro rfl; exact ex (inside hy)
  exact ⟨ne,B,⟨_,T,t⟩,b,t.dst ▸ (Finset.mem_inter.mp hy).2⟩

theorem layers (s : Small R) (h : Tri R A) (k : ℕ) :
    4 * (layer R A k).card ≤ mass (Link R A) (layer R A k) (layer R A k) + 6 ∧
      (layer R A k).card ≤ 3+3*k := by
  induction k with
  | zero =>
    rw [layer_start h]
    have a : Joined (Link R A) A A := by
      intro x hx
      refine ⟨A.erase x,?_,Finset.erase_subset _ _,fun y hy =>
        ⟨(Finset.ne_of_mem_erase hy).symm,A,h.refl,hx,Finset.mem_of_mem_erase hy⟩⟩
      rw [Finset.card_erase_of_mem hx,h.1]
    have := a.mass_le
    have := h.1
    omega
  | succ k ih =>
    have u := grow_bound (link_sym R A) (link_small s A)
      (Finset.disjoint_left.mpr fun _ l r => (Finset.mem_sdiff.mp r).2 l)
      (new_links R A k) ih.1
    rw [Finset.union_sdiff_of_subset (layer_grows R A k)] at u
    exact ⟨u.1,by omega⟩

theorem full_component (s : Small R) (stop : ∀ U, ¬Chain R U) (t : Tri R A) :
    4 * (component R A).card ≤ mass (Link R A) (component R A) (component R A) + 6 ∧
      (component R A).card ≤ 57 := by
  have eq : component R A = layer R A 18 := by
    ext x
    rw [component,Finset.mem_filter,mem_layer]
    constructor
    · rintro ⟨_,B,h,b⟩
      obtain ⟨k,hk,T,r⟩ := h.short stop
      exact ⟨k,hk,B,T,r,b⟩
    · rintro ⟨k,_,B,T,r,b⟩
      exact ⟨Finset.mem_univ _,B,⟨k,T,r⟩,b⟩
  rw [eq]
  exact layers s t 18

end
end TriangleFree.Graph.Visible
