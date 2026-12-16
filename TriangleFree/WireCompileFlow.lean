-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCompilePlan

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual Graph
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
namespace Charts
variable (D : P.Charts G M w)

/-- A contribution to a pin's signal may be read at that pin alone.
Its negative must be recoverable at the opposite pin in the same gate. -/
def Flow (v : P.I) : Prop :=
  ∃ A : Fin (P.cell v).width → Fin (P.cell v).width → Transcript n m → ℚ,
    (∀ z, G.Admissible M z → ∀ i x, D.Sees (D.reader ⟨v,i⟩) x z →
      D.signal (D.reader ⟨v,i⟩) x ⟨v,i⟩ = ∑ j, A i j x) ∧
    ∀ z, G.Admissible M z → ∀ i j x y,
      D.Sees (D.reader ⟨v,i⟩) x z → D.Sees (D.reader ⟨v,j⟩) y z →
        A i j x = -A j i y

theorem sees_unique {v : P.I} {x y z : Transcript n m}
    (hx : D.Sees v x z) (hy : D.Sees v y z) : x = y :=
  hx.restriction.trans hy.restriction.symm

/-- All ports with a common designated chart use the normalized
difference of signals. When there are no ports the test is vacuous. -/
theorem flow_of_balance {v : P.I} (c : P.I)
    (same : ∀ i, D.reader ⟨v,i⟩ = c)
    (zero : ∀ x, D.Valid c x → ∑ i, D.signal c x ⟨v,i⟩ = 0) : D.Flow v := by
  refine ⟨fun i j x => (D.signal c x ⟨v,i⟩ - D.signal c x ⟨v,j⟩) / (P.cell v).width,?_,?_⟩
  · intro z hz i x hx
    rw [same] at hx ⊢
    have pos : 0 < (P.cell v).width := Nat.zero_lt_of_lt i.isLt
    have nz : ((P.cell v).width : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    simp only [div_eq_mul_inv]
    rw [← sum_mul,← div_eq_mul_inv,sum_sub_distrib,zero x ⟨z,hz,hx⟩,sub_zero,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,eq_div_iff nz,mul_comm]
  intro z _ i j x y hx hy
  rw [same] at hx hy
  rw [D.sees_unique hx hy,← neg_div,neg_sub]

theorem flow_of_trails {v : P.I} (same : ∀ i, D.reader ⟨v,i⟩ = v)
    (net : ∀ x, D.Valid v x → ∃ (j : ℕ) (I : Finset (Fin j)) (f g : Fin j → Fin (P.cell v).width),
       ∀ i, D.signal v x ⟨v,i⟩ = (Trails.net f g I {i} : ℚ)) : D.Flow v := by
  apply D.flow_of_balance v same
  intro x hx
  obtain ⟨j,I,f,g,h⟩ := net x hx
  rw [sum_congr rfl (fun i _ => h i),← Int.cast_sum,Trails.net_single]
  simp [Trails.net,Trails.below]

end Charts
end TriangleFree.Wiring.Panel
