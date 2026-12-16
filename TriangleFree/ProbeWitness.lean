-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeSplit

@[expose] public section

/-! Local conic witnesses for physical degree-two stars. Two unit atoms
suffice for any observation and laminar family, with one atom at the
reference when there is no need to split. -/
namespace TriangleFree.Dual
variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
    {F : Table n m ℚ} {C Ω : Type*} [Fintype Ω] (P : Observations W C Ω)
    {c : Fin n → ℚ} {v : Fin n} {a : C}

theorem Observations.twoWitness
    (seen : ∀ i, (v,i) ∈ P.visible a) (ok : Fin m → Prop)
    (dom : ∀ X, X ∈ S v ↔ TwoBits ok X) (w : Vec m)
    (score : ∀ X, F v X = value w X) (ref : A v ∈ S v)
    (B : Ω → Word m) (valid : ∀ x, 0 < P.mass a x → B x ∈ S v)
    (bal : ∀ x, 0 < P.mass a x → ∑ i, P.signal a x (v,i) = 0)
    (signs : ∀ x, 0 < P.mass a x → ∀ i, |P.signal a x (v,i)| = |diff (A v) (B x) i|)
    (pays : c v ≤ ∑ x, P.mass a x * (F v (B x) - F v (A v))) : P.Witness S A F c v := by
  refine ⟨a, fun x => F v (B x) - F v (A v), seen, pays, ?_⟩
  intro x pos L lam
  have matchX : SignedBits.Match (A v) (B x) (fun i => P.signal a x (v,i)) := signs x pos
  obtain ⟨R,T,hr,ht,eq,cuts⟩ := matchX.group ((dom _).mp ref)
    ((dom _).mp (valid x pos)) (bal x pos) lam
  let μ (X : Word m) : ℚ := (if X = R then 1 else 0) + (if X = T then 1 else 0)
  have applyμ (f : Word m → ℚ) : ∑ X ∈ S v, μ X * f X = f R + f T := by
    simp [μ, add_mul, Finset.sum_add_distrib, (dom _).mpr hr, (dom _).mpr ht]
  refine ⟨μ, fun X _ => ?_, fun U hu => ?_, ?_⟩
  · unfold μ
    split <;> split <;> norm_num
  · rw [applyμ]
    exact cuts U hu
  · rw [applyμ]
    simp only [score]
    linarith [eq w]

end TriangleFree.Dual
