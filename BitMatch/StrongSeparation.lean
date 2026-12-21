-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.RankTime
public import BitMatch.RankOracle

@[expose] public section

/-! A common polynomial bit bound for strong separation of the two real
hulls. Only the test point is required to have a finite rational input.
The right hand side is the first integer in a nonempty answer. -/
namespace BitMatch.Rank
open TriangleFree TriangleFree.Strong Turing.MultiTapeTM

def separator : List Bool → List Bool := separateWith (machine 462)

theorem separator_time : RationalLP.TidyPolyTime separator :=
  separateWith_time (dispatch_poly (step_time 462) (step_short 462))

theorem separator_spec {n m : ℕ} (G : Graph n m) (x : Vec m) (mode : Bool) :
    let a := separator (mode :: instanceBits G x)
    let P := hull (family G mode)
    (a = [] ∧ lift x ∈ P) ∨ ∃ (q : Fin m → ℤ) (b : ℤ),
      a = encList encIntBin (b :: List.ofFn q) ∧ a ≠ [] ∧
      (∀ z ∈ P, z ⬝ᵥ castRow q ≤ (b : ℝ)) ∧ (b : ℝ) < lift x ⬝ᵥ castRow q := by
  rcases separateWith_spec (machine_spec 462 le_rfl) G x mode with
    inside | ⟨q,b,ans,h⟩
  · exact .inl inside
  refine .inr ⟨q,b,ans,?_,h⟩
  intro e
  have he : encList encIntBin (b :: List.ofFn q) = encList encIntBin [] :=
    ans.symm.trans e
  exact List.cons_ne_nil _ _ ((encList encIntBin).injective he)

theorem separator_membership {n m : ℕ} (G : Graph n m) (x : Vec m) (mode : Bool) :
    separator (mode :: instanceBits G x) = [] ↔ lift x ∈ hull (family G mode) := by
  rcases separator_spec G x mode with ⟨e,inside⟩|⟨_,_,_,ne,valid,sep⟩
  · exact iff_of_true e inside
  · exact iff_of_false ne (fun inside => sep.not_ge (valid _ inside))

end BitMatch.Rank
