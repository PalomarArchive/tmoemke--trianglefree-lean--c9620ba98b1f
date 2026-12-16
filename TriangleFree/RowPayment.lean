-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.History

@[expose] public section

/-!
A parity test which has become a single projected coordinate can
be priced linearly. This remains true for arbitrarily many tests
at one gate and any number of previous projections.
-/
namespace TriangleFree.Dual
open scoped Classical

variable {n m : ℕ} {S : Domain n m} {G H : Table n m ℝ} {R : Family n m}
    {π : Port n m → ℝ} {fee : Row n m → ℝ} {r : Row n m}
    {f : Fin n → Word m → Word m}

def Reads (r : Row n m) (f : Fin n → Word m → Word m) :=
  ∀ t ∈ r, ∃ a : Fin m, ∀ X, result t X = if f t.1 X a then 1 else 0

theorem Reads.linear (h : Reads r f) :
    ∃ p : Fin n → Prices ℝ m, ∀ v X, pay (p v) (f v X) = rowScore r v X := by
  choose a atGate using fun t : ↥r => h t t.property
  refine ⟨fun v j => ∑ t ∈ r.attach, if v = t.val.1 ∧ j = a t then 1 else 0,?_⟩
  intro v X
  rw [rowScore,← Finset.sum_attach]
  simp only [pay,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hv : v = t.val.1
  · subst v
    simp only [true_and,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
      ↓reduceIte,test,atGate t X]
    unfold asScalar
    split <;> simp only [ZMod.val_one,ZMod.val_zero,Nat.cast_one,Nat.cast_zero]
  simp [hv]

/-- Price a row directly on the original words, or optimize over the
old fibers and charge the projected coordinates. The two gatewise
maxima are identical and attained. -/
theorem Reads.reprice (h : Reads r f) (new : r ∉ R)
    (fiber : ∀ v, FiberMax (S v) (priced G R π fee v) (f v) (H v)) :
    ∃ p : Fin n → Prices ℝ m, ∀ (b : ℝ) (v : Fin n),
      FiberMax (S v)
        (priced G (insert r R) π (fun s => if s = r then b else fee s) v)
        (f v) (adjust (H v) (b • p v)) := by
  obtain ⟨p,hp⟩ := h.linear
  refine ⟨p,fun b v => ?_⟩
  have eq (X : Word m) :
      priced G (insert r R) π (fun s => if s = r then b else fee s) v X =
      priced G R π fee v X + pay (b • p v) (f v X) := by
    have e : pay (b • p v) (f v X) = b * rowScore r v X := by
      rw [← hp]
      simp only [pay,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [e,priced,Finset.sum_insert new,ite_eq_left (rfl : r = r),priced,add_comm (b * _),
      ← add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_right (show s ≠ r from
      fun t => new (t ▸ hs))]
  constructor
  · intro X hx
    rw [eq,adjust]
    exact add_le_add_left ((fiber v).bound X hx) _
  intro U hu
  obtain ⟨X,hx,rfl,hX⟩ := (fiber v).attained U hu
  exact ⟨X,hx,rfl,by rw [eq,hX,adjust]⟩

end TriangleFree.Dual
