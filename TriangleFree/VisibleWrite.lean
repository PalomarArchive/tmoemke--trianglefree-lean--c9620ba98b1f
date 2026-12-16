-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisiblePatch

@[expose] public section

namespace TriangleFree.Graph.Visible

variable {α : Type*} {P Q : α → α → Bool} {p : ℕ → α} {u : ℕ → State}

def Fits (P : α → α → Bool) (p : ℕ → α) (u : ℕ → State) :=
  Valid (read P p 0) (read P p 10) u

theorem Fits.step (h : Fits P p u) (i : ℕ) (hi : i < 10) : legal (u i) (u (i+1)) :=
  h.2.2 ⟨i,hi⟩

theorem Fits.link (h : Fits P p u) (i : ℕ) (hi : i < 10) : (u i).c = (u (i+1)).a := by
  have e := h.step i hi
  simp only [legal,Bool.and_eq_true,beq_iff_eq] at e
  exact e.1.1

namespace Track
variable (T : Track (Union P Q) p)
include T

theorem writeA (h : Fits P p u) (i : ℕ) (hi : i ≤ 10) :
    patch P p u (p i) (p (i+2)) = (u i).a := by
  by_cases a : i < 2
  · rw [patch_off _ _ (T.inactive (by omega) (by omega) (.inl a))]
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl|rfl
    · rw [h.1]; rfl
    · rw [← h.link 0 (by decide),h.1]; rfl
  by_cases b : i = 10
  · subst i
    rw [patch_off _ _ (T.inactive (by omega) (by omega) (.inr (by omega))),h.2.1]; rfl
  have s : Scope p (p i) (p (i+2)) i (i+2) :=
    ⟨by omega,by omega,by omega,le_rfl,.inl ⟨rfl,rfl⟩⟩
  rw [T.patch_on _ _ s]
  simp [shade]

theorem writeB (h : Fits P p u) (i : ℕ) (hi : i ≤ 10) :
    patch P p u (p (i+1)) (p (i+2)) = (u i).b := by
  by_cases a : i = 0
  · subst i
    rw [patch_off _ _ (T.inactive (by omega) (by omega) (.inl (by omega))),h.1]; rfl
  by_cases b : i = 10
  · subst i
    rw [patch_off _ _ (T.inactive (by omega) (by omega) (.inr (by omega))),h.2.1]; rfl
  have s : Scope p (p (i+1)) (p (i+2)) (i+1) (i+2) :=
    ⟨by omega,by omega,by omega,by omega,.inl ⟨rfl,rfl⟩⟩
  rw [T.patch_on _ _ s]
  simp [shade]

theorem writeC (h : Fits P p u) (i : ℕ) (hi : i ≤ 10) :
    patch P p u (p (i+1)) (p (i+3)) = (u i).c := by
  rcases hi.eq_or_lt with rfl|lt
  · rw [patch_off _ _ (T.inactive (by omega) (by omega) (.inr (by omega))),h.2.1]; rfl
  rw [h.link _ lt]
  exact T.writeA h (i+1) (by omega)

theorem write_read (h : Fits P p u) (i : ℕ) (hi : i ≤ 10) :
    read (patch P p u) p i = u i := by
  rw [read,T.writeA h i hi,T.writeB h i hi,T.writeC h i hi]

theorem union_patch (u : ℕ → State) (x y : α) (e : patch P p u x y = true) :
    Union P Q x y := by
  by_cases k : Active p x y
  · obtain ⟨i,j,a,b,c,d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := k <;>
      exact T.adj _ _ (by omega) (by omega) (by unfold Near; omega)
  exact Or.inl ((patch_off _ _ k).symm.trans e)

variable [Fintype α] [DecidableEq α]

theorem fits_inv (A : Good P) (B : Good Q) (h : Fits P p u) :
    Fits Q p (fun i => (u i).inv) := by
  refine ⟨?_,?_,fun i => legal_inv _ _ (h.2.2 i)⟩
  · dsimp only; rw [h.1,T.anti A B _ (by decide)]
  · dsimp only; rw [h.2.1,T.anti A B _ (by decide)]

theorem active_excl (A : Good P) (B : Good Q) {x y : α} (e : Active p x y) :
    Q x y = !(P x y) := by
  have E {i j : ℕ} (a : 2 ≤ i) (b : i < j) (c : j ≤ 11) (d : j ≤ i+2) :
      Q (p i) (p j) = !(P (p i) (p j)) := by
    obtain ⟨k,rfl⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
    apply T.quad_excl A B k (by omega)
    simp only [quad,Finset.mem_insert,Finset.mem_singleton]
    have l : j = k+3 ∨ j = k+4 := by omega
    exact .inr (.inr (l.imp (congrArg p) (congrArg p)))
  obtain ⟨i,j,a,b,c,d,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · exact E a b c d
  rw [A.sym,B.sym]
  exact E a b c d

end Track
end TriangleFree.Graph.Visible
