-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Adjusted

@[expose] public section

/-!
A difference of projected maximizers is a variation after contraction.
Use attaining lifts at both ends, so the value of the pair is computed
from the actual gate scores before the change of prices.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual TriangleFree.Restore TriangleFree.ParitySystem
open scoped Classical
noncomputable section

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

def outerFlow (z : Port n m → ℤ) : Flow (n*m) := fun j =>
  if FirstCut.used B.C (finProdFinEquiv.symm j) then 0 else z (finProdFinEquiv.symm j)

private theorem projected_lift (U : Assignment n m) (hu : ∀ v, U v ∈ B.dom v) :
    ∃ X : Assignment n m, pack X ∈ product S ∧ B.C.firstProject B.word B.same X = U ∧
      weight G (pack X) = eval U B.score := by
  choose X hx proj eq using fun v => (B.C.first_fiber B.word B.same S G v).attained _ (hu v)
  refine ⟨X, by simpa using hx, funext proj, ?_⟩
  rw [weight, read_pack]
  exact Finset.sum_congr rfl fun v _ => eq v

private theorem cut_mark (X : Assignment n m) (i : Fin B.k) :
    (FirstCut.cut B.C S G B.word).mark (pack X) i =
      B.C.firstProject B.word B.same X (B.C.left i).1 (B.C.left i).2 := by
  rw [B.C.first_project_mark]
  simp only [FirstCut.cut, Cut.mark, FirstCut.relative, pack, Equiv.symm_apply_apply]
  exact (by decide : ∀ a b x y : Bool, (xor x a != xor y b) = xor (xor a b) (xor x y)) _ _ _ _

private theorem total_payment (σ : Port n m → ℝ) (fee : ℝ) (U : Assignment n m) :
    eval U (B.adjusted σ fee) = eval U B.score +
      ((∑ p : Port n m, σ p * indicator (U p.1 p.2)) +
        fee * ∑ i, asScalar (U (B.C.left i).1 (B.C.left i).2)) := by
  simp only [eval, adjusted, adjust, B.C.first_payment, Finset.sum_add_distrib,
    Fintype.sum_prod_type, priceScore, ← Finset.mul_sum]
  congr 3
  rw [Finset.sum_comm]
  simp

private theorem score_difference (σ : Port n m → ℝ) (fee : ℝ) {U V : Assignment n m}
    (hu : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (U v))
    (hv : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (V v))
    (z : Port n m → ℤ)
    (hz : ∀ p, z p = (if U p.1 p.2 then 1 else 0) - (if V p.1 p.2 then 1 else 0)) :
    eval U B.score - eval V B.score = -price σ z - fee * ∑ i, (z (B.C.left i) : ℝ) := by
  have eq : eval U (B.adjusted σ fee) = eval V (B.adjusted σ fee) :=
    Finset.sum_congr rfl fun v _ =>
      le_antisymm ((hv v).2 _ (hu v).1) ((hu v).2 _ (hv v).1)
  have change (p : Port n m) : (z p : ℝ) = indicator (U p.1 p.2) - indicator (V p.1 p.2) := by
    rw [hz]
    simp [indicator, apply_ite Int.cast]
  have prices : price σ z = (∑ p : Port n m, σ p * indicator (U p.1 p.2)) -
      ∑ p : Port n m, σ p * indicator (V p.1 p.2) := by
    simp only [price, change, mul_sub, Finset.sum_sub_distrib, mul_comm]
  rw [B.total_payment, B.total_payment] at eq
  rw [prices]
  simp only [change, Finset.sum_sub_distrib, indicator, asScalar] at eq ⊢
  linarith

/-- The exterior change and all individual mark changes have the
value forced by equality of the two adjusted scores. -/
theorem post_pair (σ : Port n m → ℝ) (fee : ℝ) {U V : Assignment n m}
    (hu : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (U v))
    (hv : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (V v))
    (z : Port n m → ℤ)
    (hz : ∀ p, z p = (if U p.1 p.2 then 1 else 0) - (if V p.1 p.2 then 1 else 0)) :
    (FirstCut.step B.C S G B.word).Post (B.outerFlow z) (fun i => z (B.C.left i))
      (-price σ z - fee * ∑ i, (z (B.C.left i) : ℝ)) := by
  obtain ⟨X,hx,ex,wx⟩ := B.projected_lift U (fun v => (hu v).1)
  obtain ⟨Y,hy,ey,wy⟩ := B.projected_lift V (fun v => (hv v).1)
  let F := FirstCut.step B.C S G B.word
  have pair := Contraction.Post.pair (B := F) (pack X) (pack Y) hx hy
  have mark : F.marks (pack X) (pack Y) = fun i => z (B.C.left i) := by
    funext i
    simp only [F, FirstCut.step, Contraction.marks, Finset.notMem_empty, ite_false, delta,
      B.cut_mark, ex, ey, hz]
  have change : F.outside (pack X) (pack Y) = B.outerFlow z := by
    funext j
    obtain ⟨p,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective j
    by_cases h : FirstCut.used B.C p
    · simp [F, Contraction.outside, FirstCut.step, FirstCut.cut, delta, outerFlow,
        FirstCut.exterior, h]
    have off : B.outside p := fun i =>
      ⟨fun e => h (.inl ⟨i,e.symm⟩), fun e => h (.inr ⟨i,e.symm⟩)⟩
    simp only [F, Contraction.outside, FirstCut.step, FirstCut.cut, delta, outerFlow,
      FirstCut.exterior, pack, Equiv.symm_apply_apply, h, ite_false, hz]
    rw [← ex, ← ey, B.C.first_project_outside B.word B.same X p off,
      B.C.first_project_outside B.word B.same Y p off]
  have cost : F.price (pack X) - F.price (pack Y) =
      -price σ z - fee * ∑ i, (z (B.C.left i) : ℝ) := by
    change weight G (pack X) - weight G (pack Y) = _
    rw [wx,wy,B.score_difference σ fee hu hv z hz]
  rwa [change, mark, cost] at pair

end
end TriangleFree.Search.FirstCycle
