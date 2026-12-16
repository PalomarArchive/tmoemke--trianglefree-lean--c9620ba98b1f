-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleEar

@[expose] public section

namespace TriangleFree.Graph.Visible

open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α] {R : α → α → Prop} {A : Finset α}

theorem wheel_closed
    (tight : mass (Link R A) (component R A) (component R A) + 4 = 4 * (component R A).card)
    (high : ∀ x ∈ component R A, 3 ≤ ((component R A).filter (Link R A x)).card)
    {x : α} (hx : x ∈ component R A)
    (rim : let N := (component R A).filter (Link R A x); 2*N.card ≤ mass (Link R A) N N) :
    component R A = insert x ((component R A).filter (Link R A x)) := by
  let S := component R A
  let N := S.filter (Link R A x)
  obtain ⟨C,h,hc⟩ := (Finset.mem_filter.mp hx).2
  have inside : C ⊆ insert x N := by
    intro y hy
    by_cases e : y = x
    · exact Finset.mem_insert.mpr (.inl e)
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.sub hy,Ne.symm e,C,h,hc,hy⟩)
  have nx : x ∉ N := fun g => (Finset.mem_filter.mp g).2.1 rfl
  have sub : insert x N ⊆ S := Finset.insert_subset hx (Finset.filter_subset _ _)
  have rich : 4 * (insert x N).card ≤ mass (Link R A) (insert x N) (insert x N) + 4 := by
    have m := insert_mass (link_sym R A) N nx
    have q : N.filter (Link R A x) = N :=
      Finset.filter_eq_self.mpr fun _ hy => (Finset.mem_filter.mp hy).2
    rw [q] at m
    rw [Finset.card_insert_of_notMem nx]
    change 2 * N.card ≤ mass (Link R A) N N at rim
    omega
  exact (tight_closed h inside sub rich tight.le (fun y hy _ => high y hy)).symm

omit [Fintype α] in
theorem tri_rich {B : Finset α} (h : Reach R A B) :
    4 * B.card ≤ mass (Link R A) B B + 6 := by
  have j : Joined (Link R A) B B := by
    intro x hx
    refine ⟨B.erase x,?_,Finset.erase_subset _ _,fun y hy =>
      ⟨(Finset.ne_of_mem_erase hy).symm,B,h,hx,Finset.mem_of_mem_erase hy⟩⟩
    rw [Finset.card_erase_of_mem hx,h.end_tri.1]
  have := j.mass_le
  have := h.end_tri.1
  omega

theorem last_ear
    (tight : mass (Link R A) (component R A) (component R A) + 6 = 4 * (component R A).card)
    (size : 4 ≤ (component R A).card) {C : Finset α} (reach : Reach R A C) :
    ∃ x ∈ component R A, x ∉ C ∧ ((component R A).filter (Link R A x)).card ≤ 2 := by
  by_contra g
  have high (x : α) (hx : x ∈ component R A) (ex : x ∉ C) :
      3 ≤ ((component R A).filter (Link R A x)).card := by
    by_contra k
    exact g ⟨x,hx,ex,by omega⟩
  have eq := tight_closed reach (Finset.Subset.refl C) reach.sub
    (tri_rich reach) tight.le high
  have s := reach.end_tri.1
  rw [eq] at s
  omega

end TriangleFree.Graph.Visible
