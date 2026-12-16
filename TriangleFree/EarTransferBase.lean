-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleDeficit
public import TriangleFree.VisibleRigid

@[expose] public section

/-! A visible triangle touching any link of the component is wholly in it.
Consequently local colors can be spliced into the original paint tables. -/
namespace TriangleFree.Graph.Visible
open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {A : Finset α} {x y z : α} {P U : α → α → Bool}

theorem Link.enlarge (h : Link R A x y)
    (sym : ∀ i j, R i j → R j i) (irr : ∀ i, ¬ R i i) (hx : R x z) (hy : R y z) :
    Link R A x z ∧ Link R A y z := by
  have hr := link_sub h
  obtain ⟨d,B,r,b,c⟩ := h
  have dx : x ≠ z := by rintro rfl; exact irr x hx
  have dy : y ≠ z := by rintro rfl; exact irr y hy
  let C : Finset α := {x,y,z}
  have t : Tri R C := by
    refine ⟨by simp [C,d,dx,dy],?_⟩
    intro i hi j hj ne
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | (apply sym; assumption)
  have size : 2 ≤ (B ∩ C).card := by
    have sub : ({x,y} : Finset α) ⊆ B ∩ C := by
      simp [C,b,c]
    simpa [d] using Finset.card_le_card sub
  have e := r.step t size
  exact ⟨⟨dx,C,e,by simp [C],by simp [C]⟩,⟨dy,C,e,by simp [C],by simp [C]⟩⟩

def splice (R : α → α → Prop) (A : Finset α) (P U : α → α → Bool) (x y : α) : Bool :=
  if Link R A x y then U x y else P x y

theorem splice_on (h : Link R A x y) : splice R A P U x y = U x y := by
  simp [splice,h]

theorem splice_off (h : ¬ Link R A x y) : splice R A P U x y = P x y := by
  simp [splice,h]

theorem splice_symm (R : α → α → Prop) (A : Finset α)
    (hp : ∀ i j, P i j = P j i) (hu : ∀ i j, U i j = U j i) (i j : α) :
    splice R A P U i j = splice R A P U j i := by
  by_cases h : Link R A i j
  · rw [splice_on h,splice_on (link_sym _ _ _ _ h),hu]
  · have g : ¬ Link R A j i := fun e => h (link_sym _ _ _ _ e)
    rw [splice_off h,splice_off g,hp]

theorem splice_sub (inc : ∀ i j, P i j = true → R i j) (i j : α)
    (h : splice R A P U i j = true) : R i j := by
  by_cases g : Link R A i j
  · exact link_sub g
  · rw [splice_off g] at h; exact inc i j h

theorem splice_safe (sym : ∀ i j, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (inc : ∀ i j, P i j = true → R i j) (hp : Safe P) (hu : Safe U) :
    Safe (splice R A P U) := by
  intro i j k ij ik jk
  have a := splice_sub inc _ _ ij
  have b := splice_sub inc _ _ ik
  have c := splice_sub inc _ _ jk
  by_cases h : Link R A i j
  · obtain ⟨f,g⟩ := h.enlarge sym irr b c
    rw [splice_on h] at ij
    rw [splice_on f] at ik
    rw [splice_on g] at jk
    exact hu _ _ _ ij ik jk
  have notik : ¬ Link R A i k := fun l => h (l.enlarge sym irr a (sym _ _ c)).1
  have notjk : ¬ Link R A j k := fun l =>
    h (link_sym _ _ _ _ (l.enlarge sym irr (sym _ _ a) (sym _ _ b)).1)
  rw [splice_off h] at ij
  rw [splice_off notik] at ik
  rw [splice_off notjk] at jk
  exact hp _ _ _ ij ik jk

variable [Fintype α]

theorem Link.vertices (h : Link R A x y) : x ∈ component R A ∧ y ∈ component R A := by
  obtain ⟨_,B,r,hx,hy⟩ := h
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,B,r,hx⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,B,r,hy⟩⟩

theorem count_link (P : α → α → Bool) (R : α → α → Prop) (A : Finset α) (x : α) :
    (count P (Link R A) (component R A) x : ℚ) =
      ∑ y, if Link R A x y then bit (P x y) else 0 := by
  have e : (component R A).filter (fun y => Link R A x y ∧ P x y = true) =
      Finset.univ.filter (fun y => Link R A x y ∧ P x y = true) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h.1.vertices.2,h⟩⟩
  unfold count
  rw [e]
  simp [← Finset.sum_boole,bit,ite_and]

theorem splice_deg (h : ∀ x ∈ component R A, count U (Link R A) (component R A) x =
    count P (Link R A) (component R A) x) : deg (splice R A P U) = deg P := by
  funext x
  by_cases hx : x ∈ component R A
  · have e := congrArg (Nat.cast : ℕ → ℚ) (h x hx)
    rw [count_link,count_link] at e
    unfold deg
    apply sub_eq_zero.mp
    rw [← sub_eq_zero] at e
    rw [← Finset.sum_sub_distrib] at e ⊢
    convert e using 1
    apply Finset.sum_congr rfl
    intro y _
    by_cases g : Link R A x y
    · simp [splice_on g,g]
    · simp [splice_off g,g]
  · unfold deg
    exact Finset.sum_congr rfl fun _ _ => congrArg bit (splice_off (fun g => hx g.vertices.1))

end
end TriangleFree.Graph.Visible
