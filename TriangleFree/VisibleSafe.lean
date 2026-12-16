-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleWrite

@[expose] public section

namespace TriangleFree.Graph.Visible

variable {α : Type*} {P Q : α → α → Bool} {p : ℕ → α} {u : ℕ → State}

namespace Track
variable (T : Track (Union P Q) p)
include T

theorem no_triple (h : Fits P p u) {i j k : ℕ} (a : i < j) (b : j < k)
    (lo : 2 ≤ j) (hi : j ≤ 11) (near : k ≤ i+2)
    (r : patch P p u (p i) (p j) = true) (s : patch P p u (p i) (p k) = true)
    (t : patch P p u (p j) (p k) = true) : False := by
  obtain ⟨l,rfl,rfl,rfl⟩ : ∃ l, i = l+1 ∧ j = l+2 ∧ k = l+3 :=
    ⟨j-2,by omega,by omega,by omega⟩
  have e : l < 10 := by omega
  rw [T.writeB h l e.le] at r
  rw [T.writeC h l e.le] at s
  rw [T.writeB h (l+1) (by omega)] at t
  have f := h.step l e
  simp [legal,r,s,t] at f

variable [Fintype α] [DecidableEq α]

theorem get_index (A : Good P) (B : Good Q) (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 11)
    (y : α) (s : patch P p u (p i) y = true) :
    ∃ k, y = p k ∧ k < 14 ∧ Near i k := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  have d := T.quad_only A B j (by omega) y (T.union_patch _ _ _ s)
  simp only [quad,Finset.mem_insert,Finset.mem_singleton] at d
  rcases d with d|d|d|d <;> exact ⟨_,d,by omega,by unfold Near; omega⟩

theorem no_inside (A : Good P) (B : Good Q) (h : Fits P p u) {i j : ℕ}
    (a : 2 ≤ i) (b : i < j) (c : j ≤ 11) (d : j ≤ i+2) (z : α)
    (r : patch P p u (p i) (p j) = true) (s : patch P p u (p i) z = true)
    (t : patch P p u (p j) z = true) : False := by
  obtain ⟨k,rfl,kb,ik⟩ := T.get_index A B i a (by omega) z s
  obtain ⟨l,e,lb,jl⟩ := T.get_index A B j (by omega) c (p k) t
  have kl := T.inj _ _ kb lb e
  subst l
  obtain ⟨ki,_,_⟩ := ik
  obtain ⟨kj,_,_⟩ := jl
  rcases lt_or_gt_of_ne ki with ik|ki
  · rcases lt_or_gt_of_ne kj with jk|kj
    · exact T.no_triple h b jk (by omega) c (by omega) r s t
    · rw [T.patch_sym _ A.sym] at t
      exact T.no_triple h ik kj (by omega) (by omega) d s r t
  · rw [T.patch_sym _ A.sym] at s t
    exact T.no_triple h ki b a (by omega) (by omega) s t r

theorem no_active (A : Good P) (B : Good Q) (h : Fits P p u)
    (x y z : α) (r : patch P p u x y = true) (s : patch P p u x z = true)
    (t : patch P p u y z = true) : ¬Active p x y := by
  rintro ⟨i,j,a,b,c,d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact T.no_inside A B h a b c d z r s t
  rw [T.patch_sym _ A.sym] at r
  exact T.no_inside A B h a b c d z r t s

theorem patch_safe (A : Good P) (B : Good Q) (h : Fits P p u) : Safe (patch P p u) := by
  intro x y z r s t
  have r' := (T.patch_sym u A.sym _ _).trans r
  have s' := (T.patch_sym u A.sym _ _).trans s
  have t' := (T.patch_sym u A.sym _ _).trans t
  exact A.safe _ _ _ ((patch_off _ _ (T.no_active A B h _ _ _ r s t)).symm.trans r)
    ((patch_off _ _ (T.no_active A B h _ _ _ s r t')).symm.trans s)
    ((patch_off _ _ (T.no_active A B h _ _ _ t r' s')).symm.trans t)

theorem patch_deg (A : Good P) (B : Good Q) (h : Fits P p u) :
    deg (patch P p u) = deg P := by
  funext x
  by_cases k : ∃ i, i < 10 ∧ x = p (i+2)
  · obtain ⟨i,hi,rfl⟩ := k
    rw [(T.quad_sat A B i hi).2]
    have cc : ∑ y ∈ quad p i, bit (patch P p u (p (i+2)) y) = 2 := by
      rw [T.quad_sum _ i hi,T.patch_sym _ A.sym _ (p i),T.patch_sym _ A.sym _ (p (i+1)),
        T.writeA h i hi.le,T.writeB h i hi.le,T.writeB h (i+1) hi,T.writeC h (i+1) hi]
      exact legal_tally _ _ (h.step i hi)
    refine Eq.trans ?_ cc
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    cases e : patch P p u (p (i+2)) y
    · rfl
    exact (hy (T.quad_only A B i hi y (T.union_patch _ _ _ e))).elim
  unfold deg
  refine Finset.sum_congr rfl fun y _ => congrArg bit (patch_off P u ?_)
  rintro ⟨i,j,a,b,c,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact k ⟨i-2,by omega,congrArg p (by omega)⟩
  · exact k ⟨j-2,by omega,congrArg p (by omega)⟩

end Track
end TriangleFree.Graph.Visible
