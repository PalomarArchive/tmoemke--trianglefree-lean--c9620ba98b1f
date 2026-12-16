-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleChain

@[expose] public section

/-! Reachability under edge sharing. Shortest walks have no chords. -/
namespace TriangleFree.Graph.Visible

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
  {A B C : Finset α} {k : ℕ}

def Tri (R : α → α → Prop) (A : Finset α) : Prop :=
  A.card = 3 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y

structure Route (R : α → α → Prop) (A B : Finset α) (k : ℕ) (T : ℕ → Finset α) : Prop where
  src : T 0 = A
  dst : T k = B
  all : ∀ i, i ≤ k → Tri R (T i)
  next : ∀ i, i < k → 2 ≤ (T i ∩ T (i+1)).card

def Reach (R : α → α → Prop) (A B : Finset α) : Prop := ∃ k T, Route R A B k T

omit [DecidableEq α] in
theorem Tri.sub {x y : α} (t : Tri R A) (hx : x ∈ A) (hy : y ∈ A) (e : x ≠ y) :
    R x y := t.2 x hx y hy e

theorem Tri.refl (h : Tri R A) : Reach R A A :=
  ⟨0,fun _ => A,rfl,rfl,fun _ _ => h,fun _ l => (Nat.not_lt_zero _ l).elim⟩

theorem Reach.end_tri (h : Reach R A B) : Tri R B := by
  obtain ⟨k,T,t⟩ := h
  rw [← t.dst]
  exact t.all _ le_rfl

theorem Reach.step (h : Reach R A B) (t : Tri R C) (a : 2 ≤ (B ∩ C).card) :
    Reach R A C := by
  obtain ⟨k,T,u⟩ := h
  refine ⟨k+1,fun i => if i ≤ k then T i else C,?_,?_,?_,?_⟩
  · simp [u.src]
  · simp
  · intro i _
    split
    · exact u.all i (by assumption)
    · exact t
  · intro i hi
    have le : i ≤ k := by omega
    rw [ite_eq_left le]
    rcases le.eq_or_lt with rfl|l
    · simpa [u.dst] using a
    · rw [ite_eq_left (show i+1 ≤ k by omega)]
      exact u.next i l

variable {T : ℕ → Finset α}

theorem Route.truncate (t : Route R A B k T) (i : ℕ) (hi : i ≤ k) :
    Route R A (T i) i T :=
  ⟨t.src,rfl,fun j l => t.all j (l.trans hi),fun j l => t.next j (l.trans_le hi)⟩

theorem Route.skip (t : Route R A B k T) (i j : ℕ) (ij : i+1 < j)
    (jk : j ≤ k) (s : 2 ≤ (T i ∩ T j).card) :
    ∃ k' < k, ∃ T', Route R A B k' T' := by
  let d := j-(i+1)
  have D : i+1+d = j := by unfold d; omega
  refine ⟨k-d,by omega,fun l => T (if l ≤ i then l else l+d),?_,?_,?_,?_⟩
  · simp [t.src]
  · rw [ite_eq_right (by omega),show k-d+d = k by omega,t.dst]
  · intro l hl
    exact t.all _ (by split <;> omega)
  · intro l hl
    rcases lt_trichotomy l i with ll|rfl|ll
    · rw [ite_eq_left ll.le,ite_eq_left (by omega)]
      exact t.next _ (by omega)
    · rw [ite_eq_left le_rfl,ite_eq_right (by omega),D]
      exact s
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),show l+1+d = l+d+1 by omega]
      exact t.next _ (by omega)

theorem Route.drop (t : Route R A B k T) (i : ℕ) (ik : i < k)
    (s : T i = T (i+1)) :
    ∃ k' < k, ∃ T', Route R A B k' T' := by
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ k from ik) with rfl|l
  · exact ⟨i,by omega,T,by rw [← t.dst,← s]; exact t.truncate i (by omega)⟩
  · exact t.skip i (i+2) (by omega) l (by rw [s]; exact t.next _ l)

theorem Reach.short (h : Reach R A B) (stop : ∀ U, ¬Chain R U) :
    ∃ k ≤ 18, ∃ T, Route R A B k T := by
  classical
  let d := Nat.find h
  obtain ⟨U,u⟩ : ∃ T, Route R A B d T := Nat.find_spec h
  by_cases small : d ≤ 18
  · exact ⟨d,small,U,u⟩
  have min : ¬∃ k < d, ∃ T, Route R A B k T := by
    rintro ⟨k,l,ex⟩
    exact (Nat.find_min h l ex)
  exfalso
  apply stop U
  refine ⟨fun i hi => (u.all i (by omega)).1,fun i hi => (u.all i (by omega)).2,?_,?_⟩
  · intro i hi
    have a := u.next i (by omega)
    by_contra e
    have k : (U i).card = 3 := (u.all i (by omega)).1
    have l : (U (i+1)).card = 3 := (u.all _ (by omega)).1
    have x := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (show (U i).card ≤ (U i ∩ U (i+1)).card by omega)
    have y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (show (U (i+1)).card ≤ (U i ∩ U (i+1)).card by omega)
    exact min (u.drop i (by omega) (x.symm.trans y))
  · intro i j ij hj
    by_contra c
    exact min (u.skip i j ij (by omega) (by omega))

end TriangleFree.Graph.Visible
