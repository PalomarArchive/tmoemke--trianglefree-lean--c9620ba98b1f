-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleSat

@[expose] public section

namespace TriangleFree.Graph.Visible

variable {α : Type*}

def read (P : α → α → Bool) (p : ℕ → α) (i : ℕ) : State :=
  ⟨P (p i) (p (i+2)), P (p (i+1)) (p (i+2)), P (p (i+1)) (p (i+3))⟩

def State.inv (s : State) : State := ⟨!s.a,!s.b,!s.c⟩

theorem legal_inv (s t : State) (h : legal s t) : legal s.inv t.inv := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> rcases t with ⟨_|_,_|_,_|_⟩ <;>
    first | rfl | exact absurd h (by decide)

theorem legal_tally (s t : State) (h : legal s t) :
    bit s.a + (bit s.b + (bit t.b + bit t.c)) = 2 := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> rcases t with ⟨_|_,_|_,_|_⟩ <;>
    first | exact absurd h (by decide) | norm_num [bit]

theorem bit_nat (a : Bool) : bit a = a.toNat := by cases a <;> simp [bit]

variable {P Q : α → α → Bool} {p : ℕ → α} [Fintype α] [DecidableEq α]

namespace Track
variable (T : Track (Union P Q) p)
include T

theorem antiA (A : Good P) (B : Good Q) (i : ℕ) (h : i ≤ 11) :
    Q (p i) (p (i+2)) = !(P (p i) (p (i+2))) := by
  by_cases k : i < 10
  · rw [A.sym,B.sym]
    exact T.quad_excl A B i k _ (by simp [quad])
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  exact T.quad_excl A B j (by omega) _ (by simp [quad])

theorem antiB (A : Good P) (B : Good Q) (i : ℕ) (h : i ≤ 10) :
    Q (p (i+1)) (p (i+2)) = !(P (p (i+1)) (p (i+2))) := by
  by_cases k : i < 10
  · rw [A.sym,B.sym]
    exact T.quad_excl A B i k _ (by simp [quad])
  have e : i = 10 := by omega
  subst i
  exact T.quad_excl A B 9 (by decide) _ (by simp [quad])

theorem anti (A : Good P) (B : Good Q) (i : ℕ) (h : i ≤ 10) :
    read Q p i = (read P p i).inv := by
  simp only [read,State.inv,T.antiA A B i (by omega),T.antiB A B i h,
    T.antiA A B (i+1) (by omega)]

theorem read_legal (A : Good P) (B : Good Q) (i : ℕ) (h : i < 10) :
    legal (read P p i) (read P p (i+1)) := by
  have E := (T.quad_sat A B i h).1
  rw [T.quad_sum _ i h,A.sym (p (i+2)) (p i),A.sym (p (i+2)) (p (i+1))] at E
  let s := read P p i
  let t := read P p (i+1)
  have D : s.a.toNat + s.b.toNat + t.b.toNat + t.c.toNat = 2 := by
    change bit s.a + (bit s.b + (bit t.b + bit t.c)) = 2 at E
    simp only [bit_nat, ← add_assoc] at E
    exact_mod_cast E
  have H (U : α → α → Bool) (C : Good U) :
      ¬((read U p i).b = true ∧ (read U p i).c = true ∧ (read U p (i+1)).b = true) :=
    fun ⟨a,b,c⟩ => C.safe _ _ _ a b c
  have K := H Q B
  rw [T.anti A B _ (by omega),T.anti A B _ (by omega)] at K
  have F := H P A
  change ¬(s.b = true ∧ s.c = true ∧ t.b = true) at F
  change ¬((!s.b) = true ∧ (!s.c) = true ∧ (!t.b) = true) at K
  have e : s.c = t.a := rfl
  change legal s t
  simp only [legal,e,D,beq_self_eq_true,Bool.true_and]
  rw [← e]
  cases a : s.b <;> cases b : s.c <;> cases c : t.b <;> simp [a,b,c] at F K ⊢

end Track
end TriangleFree.Graph.Visible
