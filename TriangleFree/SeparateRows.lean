-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SeparateHull
public import TriangleFree.DigitsReply

@[expose] public section

/-! A strict inequality for each feasible word. The number of words
does not enter the bit bound on a row. -/
namespace TriangleFree.Strong
open Finset
variable {m : ℕ}

def lift (x : Vec m) : Fin m → ℝ := fun i => (x i : ℝ)
def scaled (x : Vec m) (j : Fin m) : ℤ := (x j * commonDen x).num
def row (x : Vec m) (M : Word m) (j : Fin m) : ℤ :=
  scaled x j - commonDen x * incidence M j

theorem scaled_spec (x : Vec m) (j : Fin m) :
    (scaled x j : ℚ) = x j * commonDen x ∧ |scaled x j| < (2 : ℤ) ^ weightBits x := by
  have eq : gap x (Graph.single j) Graph.emptyWord = x j := by
    simp [gap,value,bit,Graph.single,Graph.emptyWord]
  obtain ⟨⟨z,hz⟩,small⟩ := scaled_gap x (Graph.single j) Graph.emptyWord
  rw [eq] at hz small
  unfold scaled
  rw [hz,Rat.num_intCast]
  rw [hz] at small
  exact ⟨rfl,by exact_mod_cast small⟩

theorem row_bound (x : Vec m) (M : Word m) (j : Fin m) :
    |row x M j| < (2 : ℤ) ^ (weightBits x + 1) := by
  have hd : (commonDen x : ℤ) ≤ 2 ^ weightBits x := by exact_mod_cast commonDen_le x
  have h : |(commonDen x : ℤ) * incidence M j| ≤ 2 ^ weightBits x := by
    cases e : M j
    · simp [incidence,e]
    · simpa [incidence,e] using hd
  unfold row
  apply (abs_sub _ _).trans_lt
  rw [pow_succ,mul_two]
  exact add_lt_add_of_lt_of_le (scaled_spec x j).2 h

theorem row_dot (x : Vec m) (M : Word m) (w : Vec m) :
    (fun j => (row x M j : ℚ)) ⬝ᵥ w = (dot w x - value w M) * commonDen x := by
  simp only [dotProduct,dot,value,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [row,Int.cast_sub,Int.cast_mul,Int.cast_natCast,(scaled_spec x j).1]
  cases e : M j <;> simp [incidence,bit,e] <;> ring

theorem row_real (x : Vec m) (M : Word m) (w : Fin m → ℝ) :
    castRow (row x M) ⬝ᵥ w =
      (lift x ⬝ᵥ w - vertex M ⬝ᵥ w) * commonDen x := by
  have he (j : Fin m) : (scaled x j : ℝ) = x j * (commonDen x : ℝ) := by
    exact_mod_cast (scaled_spec x j).1
  simp only [dotProduct,vertex,castRow,lift,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [row,Int.cast_sub,Int.cast_mul,Int.cast_natCast,he]
  ring

theorem positive_iff (x : Vec m) (M : Word m) (p : Fin m → ℤ) :
    0 < row x M ⬝ᵥ p ↔ vertex M ⬝ᵥ castRow p < lift x ⬝ᵥ castRow p := by
  have eq : ((row x M ⬝ᵥ p : ℤ) : ℝ) = castRow (row x M) ⬝ᵥ castRow p := by
    simp [castRow,dotProduct]
  have hd : 0 < (commonDen x : ℝ) := by exact_mod_cast commonDen_pos x
  rw [← Int.cast_pos (R := ℝ),eq,row_real,mul_pos_iff_of_pos_right hd,sub_pos]

theorem strict_iff (F : Word m → Prop) (x : Vec m) :
    lift x ∉ hull F ↔ ∃ p : Fin m → ℤ, (∀ j, |p j| ≤ (m.factorial : ℤ)) ∧
      ∀ M, F M → 1 ≤ row x M ⬝ᵥ p := by
  refine ⟨fun out => ?_, fun ⟨p,_,h⟩ inside => ?_⟩
  · obtain ⟨p,hp,hs⟩ := short_separator F _ out
    exact ⟨p,hp,fun M hM => Int.add_one_le_iff.mpr ((positive_iff x M p).mpr (hs M hM))⟩
  · have hs (M) (hM : F M) : vertex M ⬝ᵥ castRow p < lift x ⬝ᵥ castRow p :=
      (positive_iff x M p).mp (lt_of_lt_of_le zero_lt_one (h M hM))
    have lin : IsLinearMap ℝ (fun y => y ⬝ᵥ castRow p) :=
      ⟨fun _ _ => add_dotProduct _ _ _,fun _ _ => smul_dotProduct _ _ _⟩
    have hh : hull F ⊆ {y | y ⬝ᵥ castRow p < lift x ⬝ᵥ castRow p} := by
      apply convexHull_min _ (convex_halfSpace_lt lin _)
      rintro _ ⟨M,rfl⟩
      exact hs _ M.property
    exact lt_irrefl (lift x ⬝ᵥ castRow p) (hh inside)

end TriangleFree.Strong
