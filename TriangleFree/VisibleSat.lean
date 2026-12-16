-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleChain
public import TriangleFree.VisibleWalk

@[expose] public section

namespace TriangleFree.Graph.Visible

variable {α : Type*} [Fintype α] [DecidableEq α]

def Union (P Q : α → α → Bool) (x y : α) : Prop := P x y = true ∨ Q x y = true

def deg (P : α → α → Bool) (x : α) := ∑ y, bit (P x y)

structure Good (P : α → α → Bool) : Prop where
  sym : ∀ x y, P x y = P y x
  safe : Safe P
  small : ∀ x, deg P x ≤ 2

def quad (p : ℕ → α) (i : ℕ) := ({p i, p (i+1), p (i+3), p (i+4)} : Finset α)

variable {P Q : α → α → Bool} {p : ℕ → α}

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]

omit [DecidableEq α] in
theorem subset_sum (P : α → α → Bool) (x : α) (S : Finset α) :
    ∑ y ∈ S, bit (P x y) ≤ deg P x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bit_nonneg _)

omit [DecidableEq α] in
theorem union_card (A : Good P) (B : Good Q) (x : α) (S : Finset α)
    (h : ∀ y ∈ S, Union P Q x y) : (S.card : ℚ) ≤
    ∑ y ∈ S, bit (P x y) + ∑ y ∈ S, bit (Q x y) ∧ S.card ≤ 4 := by
  have l : (S.card : ℚ) ≤ ∑ y ∈ S, bit (P x y) + ∑ y ∈ S, bit (Q x y) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _y ∈ S, (1 : ℚ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y hy
        rcases h y hy with e|e
        · simp [e, bit]; split <;> norm_num
        · simp [e, bit]; split <;> norm_num
  have r : (S.card : ℚ) ≤ 4 := by
    linarith [(subset_sum P x S).trans (A.small x), (subset_sum Q x S).trans (B.small x)]
  exact ⟨l, by exact_mod_cast r⟩

namespace Track
variable (T : Track (Union P Q) p)
include T

omit [Fintype α] [DecidableEq α] in
theorem distinct {a b : ℕ} (ha : a < 14) (hb : b < 14) (hne : a ≠ b) :
    p a ≠ p b := fun e => hne (T.inj _ _ ha hb e)

omit [Fintype α] in
theorem quad_card (i : ℕ) (hi : i < 10) : (quad p i).card = 4 := by
  unfold quad
  have D {a b : ℕ} (h : a < b) (hb : b < 14) := T.distinct (h.trans hb) hb h.ne
  simp [D (show i < i+1 by omega) (by omega), D (show i < i+3 by omega) (by omega),
    D (show i < i+4 by omega) (by omega), D (show i+1 < i+3 by omega) (by omega),
    D (show i+1 < i+4 by omega) (by omega), D (show i+3 < i+4 by omega) (by omega)]

omit [Fintype α] in
theorem quad_edge (i : ℕ) (hi : i < 10) (y : α) (hy : y ∈ quad p i) :
    Union P Q (p (i+2)) y := by
  simp only [quad,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl|rfl <;> apply T.adj <;> first | omega | (unfold Near; omega)

theorem quad_sat (A : Good P) (B : Good Q) (i : ℕ) (hi : i < 10) :
    (∑ y ∈ quad p i, bit (P (p (i+2)) y)) = 2 ∧ deg P (p (i+2)) = 2 := by
  have h := (union_card A B _ _ (T.quad_edge i hi)).1
  rw [T.quad_card i hi] at h
  norm_num at h
  have a := subset_sum P (p (i+2)) (quad p i)
  have b := (subset_sum Q (p (i+2)) (quad p i)).trans (B.small _)
  have c := A.small (p (i+2))
  constructor <;> linarith

theorem quad_only (A : Good P) (B : Good Q) (i : ℕ) (hi : i < 10)
    (y : α) (hy : Union P Q (p (i+2)) y) : y ∈ quad p i := by
  by_contra h
  have k := (union_card A B _ (insert y (quad p i)) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hy
    · exact T.quad_edge i hi z hz)).2
  rw [Finset.card_insert_of_notMem h,T.quad_card i hi] at k
  omega

omit [Fintype α] [DecidableEq α] in
theorem swap : Track (Union Q P) p :=
  ⟨T.inj,fun i j a b h => Or.symm (T.adj i j a b h)⟩

theorem quad_excl (A : Good P) (B : Good Q) (i : ℕ) (hi : i < 10)
    (y : α) (hy : y ∈ quad p i) : Q (p (i+2)) y = !(P (p (i+2)) y) := by
  let x := p (i+2)
  have h := T.quad_edge i hi y hy
  have e := (T.quad_sat A B i hi).1
  have f := (T.swap.quad_sat B A i hi).1
  have l := (union_card A B x ((quad p i).erase y)
    (fun z hz => T.quad_edge i hi z (Finset.mem_of_mem_erase hz))).1
  rw [Finset.card_erase_of_mem hy,T.quad_card i hi] at l
  norm_num at l
  rw [← Finset.sum_erase_add _ _ hy] at e f
  change _ ≤ (∑ z ∈ (quad p i).erase y, bit (P (p (i+2)) z)) +
    (∑ z ∈ (quad p i).erase y, bit (Q (p (i+2)) z)) at l
  have le : bit (P (p (i+2)) y) + bit (Q (p (i+2)) y) ≤ 1 := by linarith
  unfold Union at h
  cases t : P (p (i+2)) y <;> cases u : Q (p (i+2)) y
  all_goals
    first | rfl | solve | (simp [t,u] at h) | norm_num [t,u,bit] at le

omit [Fintype α] in
theorem quad_sum (R : α → Bool) (i : ℕ) (hi : i < 10) :
    ∑ y ∈ quad p i, bit (R y) =
      bit (R (p i)) + (bit (R (p (i+1))) + (bit (R (p (i+3))) + bit (R (p (i+4))))) := by
  have D {a b : ℕ} (h : a < b) (hb : b < 14) := T.distinct (h.trans hb) hb h.ne
  simp [quad,D (show i < i+1 by omega) (by omega), D (show i < i+3 by omega) (by omega),
    D (show i < i+4 by omega) (by omega), D (show i+1 < i+3 by omega) (by omega),
    D (show i+1 < i+4 by omega) (by omega), D (show i+3 < i+4 by omega) (by omega)]

end Track
end TriangleFree.Graph.Visible
