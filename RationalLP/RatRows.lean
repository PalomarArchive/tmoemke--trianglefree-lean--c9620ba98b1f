-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import RationalLP.StrictTime
public import RationalLP.Codec
meta import RationalLP.StrictTime
meta import RationalLP.Codec

@[expose] public section

/-!
Clear denominators independently in each weak inequality. Include the
right-hand side in the same least common multiple. Signed numerators
are essential for the normalizing rows and for arbitrary edge prices.
-/
namespace RationalLP
open Turing.MultiTapeTM ComputableInPolyTime

abbrev QRow := List ℚ × ℚ
abbrev QRows := List QRow
abbrev QSys := ℕ × QRows
abbrev qRowEnc := encProd (encList encRat) encRat
abbrev qRowsEnc := encList qRowEnc
abbrev qSysEnc := encProd encUnary qRowsEnc

def denom (r : QRow) : ℕ := Codec.common (r.2 :: r.1)
def scaled (d : ℕ) (q : ℚ) : ℤ := ((d : ℚ) * q).num
def clearRow (r : QRow) : List ℤ × ℤ :=
  (r.1.map (scaled (denom r)), scaled (denom r) r.2)
def qfeas (q : QSys) : Bool := idecide (q.1,q.2.map clearRow)

theorem clearRow_time : ComputableInPolyTime clearRow qRowEnc iRowEnc := by
  have x := id' (encIn := qRowEnc)
  have d := rat_natCast.comp (Codec.common_time.comp ((cons encRat).comp (x.snd'.prod x.fst')))
  exact (mapWithInput (f := fun r => scaled (denom r)) x.fst'
    (rat_num.comp (rat_mul' (d.comp (fst _ _)) (snd _ _)))).prod
      (rat_num.comp (rat_mul' d x.snd'))

theorem qfeas_time : ComputableInPolyTime qfeas qSysEnc encBool := by
  have x := id' (encIn := qSysEnc)
  exact idecide_time.comp (x.fst'.prod ((ComputableInPolyTime.map clearRow_time).comp x.snd'))

theorem scaled_eq {d : ℕ} {q : ℚ} (h : q.den ∣ d) :
    (scaled d q : ℚ) = (d : ℚ) * q := by
  obtain ⟨k,rfl⟩ := h
  have eq : ((q.den * k : ℕ) : ℚ) * q = ((q.num * k : ℤ) : ℚ) := by
    rw [Nat.cast_mul,mul_right_comm,mul_comm _ q,Rat.mul_den_eq_num,
      Int.cast_mul,Int.cast_natCast]
  rw [scaled,eq,Rat.num_intCast]

theorem clearRow_iff {n : ℕ} (a : Fin n → ℚ) (b : ℚ) (x : Fin n → ℚ) :
    let d := denom (List.ofFn a,b)
    (∑ j, (scaled d (a j) : ℚ) * x j) ≤ (scaled d b : ℚ) ↔
      (∑ j, a j * x j) ≤ b := by
  intro d
  have hd : (0 : ℚ) < d := Nat.cast_pos.mpr (Codec.common_pos _)
  have dvd : ∀ q ∈ b :: List.ofFn a, Rat.den q ∣ d :=
    (Codec.common_dvd _ _).mp (dvd_refl _)
  have ha (j : Fin n) : (scaled d (a j) : ℚ) = (d : ℚ) * a j :=
    scaled_eq (dvd _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))
  simp only [ha, scaled_eq (dvd b List.mem_cons_self), mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_iff_right₀ hd

/-- The transformation preserves the feasible set point by point, also
when the number of variables or the number of inequalities is zero. -/
theorem clear_system {n m : ℕ} (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) :
    let d := fun i => denom (List.ofFn (A i),b i)
    ((List.ofFn fun i => (List.ofFn (A i),b i)).map clearRow =
      List.ofFn fun i => (List.ofFn fun j => scaled (d i) (A i j), scaled (d i) (b i))) ∧
    ∀ x : Fin n → ℚ,
      (∀ i, (∑ j, (scaled (d i) (A i j) : ℚ) * x j) ≤ (scaled (d i) (b i) : ℚ)) ↔
      ∀ i, (∑ j, A i j * x j) ≤ b i := by
  intro d
  constructor
  · simp only [List.map_ofFn,Function.comp_def,clearRow]
    rfl
  · exact fun x => forall_congr' fun i => clearRow_iff (A i) (b i) x

#guard clearRow ([-1/2,1/3], -5/4) = ([-6,4],-15)
#guard clearRow ([], -2/3) = ([], -2)
end RationalLP
