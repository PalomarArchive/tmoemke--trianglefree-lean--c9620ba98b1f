-- SPDX-License-Identifier: Apache-2.0
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Addressing and exact common denominators for rational row encodings. -/
namespace RationalLP.Codec
open Turing.MultiTapeTM ComputableInPolyTime

theorem tabulate {α : Type} {n : ℕ} {f : ℕ → α} {g : Fin n → α}
    (h : ∀ i, f i.val = g i) : (List.range n).map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact h ⟨j,by simpa using hj⟩

noncomputable def enumeration {I : Type} (xs : List I) (hn : xs.Nodup) (hc : ∀ i, i ∈ xs) :
    Fin xs.length ≃ I :=
  Equiv.ofBijective xs.get ⟨List.nodup_iff_injective_get.mp hn,
    fun i => List.mem_iff_get.mp (hc i)⟩
theorem maximum_time : ComputableInPolyTime (fun xs : List ℕ => xs.foldl max 0)
    (encList encNat) encNat := by
  have a := (fst (encProd (encList encNat) encNat) encNat).snd'
  have b := snd (encProd (encList encNat) encNat) encNat
  refine foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encNat) (par := fun xs : List ℕ => xs) (list := fun xs => xs)
    (step := fun _ => max) id' id' (const 0) ?_
    (growth := fun xs => (encList encNat xs).length) .self ?_
  · apply ((binary_le' a b).ite b a).of_enc_eq
    intro z
    simp [max_def]
  · intro xs acc y mem
    have h := length_le_encList_of_mem encNat mem
    rcases le_total acc y with hle|hle
    · rw [max_eq_right hle]
      omega
    · rw [max_eq_left hle]
      omega

def common (w : List ℚ) := (w.map Rat.den).foldl Nat.lcm 1

theorem common_pos (w : List ℚ) : 0 < common w := by
  suffices ∀ d : ℕ, 0 < d → 0 < (w.map Rat.den).foldl Nat.lcm d from this 1 (by decide)
  induction w with
  | nil => exact fun _ h => h
  | cons q _ ih => exact fun _ h => ih _ (Nat.lcm_pos h q.den_pos)

theorem common_dvd (w : List ℚ) (d : ℕ) :
    common w ∣ d ↔ ∀ q ∈ w, q.den ∣ d := by
  have aux (a : ℕ) :
      (w.map Rat.den).foldl Nat.lcm a ∣ d ↔ a ∣ d ∧ ∀ q ∈ w, q.den ∣ d := by
    induction w generalizing a with
    | nil => simp
    | cons q w ih =>
      have hl : Nat.lcm a q.den ∣ d ↔ a ∣ d ∧ q.den ∣ d :=
        ⟨fun h => ⟨dvd_trans (Nat.dvd_lcm_left _ _) h,dvd_trans (Nat.dvd_lcm_right _ _) h⟩,
          fun h => Nat.lcm_dvd h.1 h.2⟩
      simp only [List.map_cons,List.foldl_cons,ih,hl,List.forall_mem_cons,and_assoc]
  simpa [common] using aux 1

private theorem lcm_size (a b : ℕ) : (a.lcm b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  exact Nat.size_le.mpr ((Nat.lcm_le_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).trans_lt
    (Nat.size_le.mp (Nat.size_mul_le a b)))

theorem common_time : ComputableInPolyTime common (encList encRat) encNat := by
  have fold : ComputableInPolyTime (fun xs : List ℕ => xs.foldl Nat.lcm 1)
      (encList encNat) encNat := by
    have pair := fst (encProd (encList encNat) encNat) encNat
    refine foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
      (encB := encNat) (par := fun xs : List ℕ => xs) (list := fun xs => xs)
      (step := fun _ => Nat.lcm) id' id' (const 1) (binary_lcm' pair.snd' (snd _ _))
      (growth := fun xs => (encList encNat xs).length) .self ?_
    intro xs acc y mem
    have h := length_le_encList_of_mem encNat mem
    simp only [encNat_apply,Nat.size_eq_bits_len] at h ⊢
    have := lcm_size acc y
    omega
  exact fold.comp (.map rat_den)

end RationalLP.Codec
