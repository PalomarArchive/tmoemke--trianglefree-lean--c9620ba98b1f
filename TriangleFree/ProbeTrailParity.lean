-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbePartition

@[expose] public section

/-! The net count on any cut is the sum of its singleton net counts.
Its residue modulo two is the difference of the two test parities.
A block therefore contributes exactly its absolute net count. -/
namespace TriangleFree.Trails
open Finset TriangleFree.Dual
variable {E : Type} {m : ℕ} (f g : E → Fin m) (I : Finset E)

theorem below_single (T : Node m) (i : Fin m) :
    ∑ j ∈ T, below {j} {i} = below T {i} := by
  simp [below]

theorem net_single (T : Node m) :
    ∑ i ∈ T, net f g I {i} = net f g I T := by
  unfold net
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [sum_sub_distrib,below_single,below_single]

def Realizes (M X : Word m) : Prop :=
  ∀ i, parity {i} X - parity {i} M = (net f g I {i} : ZMod 2)

variable {f g I} {M X : Word m}

theorem Realizes.test (h : Realizes f g I M X) (T : Node m) :
    parity T X - parity T M = (net f g I T : ZMod 2) := by
  rw [← net_single,Int.cast_sum]
  simp only [fun i => (h i).symm, sum_sub_distrib, parity, sum_singleton]

theorem Realizes.mark (h : Realizes f g I M X) (T : Node m) (unit : |net f g I T| ≤ 1) :
    marked T M X = ((|net f g I T| : ℤ) : ℚ) := by
  have eq : parity T X = parity T M ↔ (net f g I T : ZMod 2) = 0 := by
    rw [← Realizes.test h,sub_eq_zero]
  have range := abs_le.mp unit
  have cases : net f g I T = 0 ∨ net f g I T = 1 ∨ net f g I T = -1 := by omega
  unfold marked
  simp only [eq]
  rcases cases with a | a | a <;> norm_num [a]

variable [DecidableEq E] {L : Finset (Node m)} {B : Finset (Finset E)}

theorem Groups.parity_count (p : Groups f g I L B) (M : Word m) (Z : Finset E → Word m)
    (test : ∀ J ∈ B, Realizes f g J M (Z J)) (T : Node m) (ht : T ∈ L) :
    ∑ J ∈ B, marked T M (Z J) = |∑ i ∈ T, (net f g I {i} : ℚ)| := by
  rw [← Int.cast_sum,net_single,← Int.cast_abs,← p.counts T ht,Int.cast_sum]
  exact sum_congr rfl fun J hj => Realizes.mark (test J hj) T ((p.blocks J hj).unit T ht)

end TriangleFree.Trails
