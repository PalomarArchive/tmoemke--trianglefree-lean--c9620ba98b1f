-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Contact
public import TriangleFree.FirstVariation
public import TriangleFree.FirstGeneric

@[expose] public section

/-!
Genericity in the active system after the first contraction. Exterior
prices cancel on balanced wires. The common mark fee cancels because
the total mark change is zero. This gives a zero-value variation at
the original cut, to which the transfer of genericity applies.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual
open scoped Classical

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
  {W : Wires n m} (B : FirstCycle W S G D) {σ : Port n m → ℝ} {fee : ℝ}

theorem outside_iff_unused (p : Port n m) :
    B.outside p ↔ ¬ FirstCut.used B.C p := by
  constructor
  · intro off used
    rcases used with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (off i).1 rfl
    · exact (off i).2 rfl
  · intro unused i
    exact ⟨fun e => unused (.inl ⟨i,e.symm⟩),fun e => unused (.inr ⟨i,e.symm⟩)⟩

theorem exterior_skew (skew : ∀ p, σ (W.rev p) = -σ p)
    (hzero : ∀ i, σ (B.C.left i) = 0 ∧ σ (B.C.right i) = 0)
    (p : Port n m) : σ (B.exteriorMate p) = -σ p := by
  by_cases off : B.outside p
  · rw [exteriorMate,ite_eq_left off,skew]
  rw [exteriorMate,ite_eq_right off]
  have used := not_not.mp (mt (B.outside_iff_unused p).mpr off)
  rcases used with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [(hzero i).1,neg_zero]
  · rw [(hzero i).2,neg_zero]

theorem outerFlow_closed {z : Port n m → ℤ}
    (bal : ∀ p, z p = z (B.exteriorMate p)) :
    (FirstCut.step B.C S G B.word).closed (B.outerFlow z) := by
  intro p
  have paired : B.outside (W.rev p) ↔ B.outside p :=
    ⟨fun h => by simpa only [W.inv p] using B.outside_mate h,B.outside_mate⟩
  have used : FirstCut.used B.C (W.rev p) ↔ FirstCut.used B.C p := by
    simpa only [B.outside_iff_unused,not_iff_not] using paired
  simp only [outerFlow,Equiv.symm_apply_apply,used]
  split
  · rfl
  next h =>
    have off := (B.outside_iff_unused p).mpr h
    simpa only [exteriorMate,ite_eq_left off] using bal p

theorem active_post_zero {X : Assignment n m}
    (skew : ∀ p, σ (W.rev p) = -σ p)
    (hzero : ∀ i, σ (B.C.left i) = 0 ∧ σ (B.C.right i) = 0)
    (peak : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (X v))
    {z : Port n m → ℤ}
    (hz : Variation (Link B.dom (B.adjusted σ fee) X) (portSign X) z)
    (bal : ∀ p, z p = z (B.exteriorMate p))
    (total : (∑ i, z (B.C.left i)) = 0) :
    (FirstCut.step B.C S G B.word).Post (B.outerFlow z) (fun i => z (B.C.left i)) 0 ∧
      ∀ i, z (B.C.right i) = 0 := by
  have cancel : price σ z = 0 := by
    have e := balanced_price B.exteriorMate_inv 0 σ (B.exterior_skew skew hzero) z bal
    rw [zero_add] at e
    simpa [price] using e
  have marks : ∑ i, (z (B.C.left i) : ℝ) = 0 := by exact_mod_cast total
  have post := B.post_variation σ fee peak hz
  rw [cancel,marks,neg_zero,mul_zero,sub_zero] at post
  exact post

section
variable {F : Table n m ℚ} {d π : Port n m → ℝ}
    (B : FirstCycle W S (perturb F (d+π)) D)

/-- The real part of every balanced variation is even at every port.
The reference X may be any maximizing assignment at the active prices. -/
theorem active_generic {X : Assignment n m}
    (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (W.rev p) = -π p)
    (skew : ∀ p, σ (W.rev p) = -σ p)
    (hzero : ∀ i, σ (B.C.left i) = 0 ∧ σ (B.C.right i) = 0)
    (peak : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (X v)) :
    ∀ z, Variation (Link B.dom (B.adjusted σ fee) X) (portSign X) z →
      (∀ p, z p = z (B.exteriorMate p)) → (∑ j, z (B.C.left j)) = 0 →
      ∀ p, ¬Odd (z p) := by
  intro z hz bal total p
  obtain ⟨post,erased⟩ := B.active_post_zero skew hzero peak hz bal total
  have gen := FirstCut.generic_after B.C B.word S F ind anti B.last B.start.peak B.turns
  obtain ⟨ext,marks⟩ := gen _ _ post (B.outerFlow_closed bal) total
  by_cases used : FirstCut.used B.C p
  · rcases used with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Int.not_odd_iff_even.mpr (marks i)
    · rw [erased]
      simp
  have hp := ext (finProdFinEquiv p)
  simp only [outerFlow,Equiv.symm_apply_apply,ite_eq_right used] at hp
  exact Int.not_odd_iff_even.mpr hp

/-- Adjoining the one-hot center restores the usual genericity predicate. -/
theorem active_center_generic
    (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (W.rev p) = -π p)
    (skew : ∀ p, σ (W.rev p) = -σ p)
    (hzero : ∀ i, σ (B.C.left i) = 0 ∧ σ (B.C.right i) = 0)
    (peak : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (B.current v))
    (i : Fin B.k) :
    Generic (B.centerTurn (B.adjusted σ fee) i)
      (fun z => CycleOdd.sgn (B.centerBit i z)) B.centerMate :=
  B.center_generic _ i (B.active_generic ind anti skew hzero peak)

end
end TriangleFree.Search.FirstCycle
