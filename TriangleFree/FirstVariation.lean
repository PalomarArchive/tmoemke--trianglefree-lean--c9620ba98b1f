-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FirstPair

@[expose] public section

/-!
Each tight turn at the first contracted system is a difference of two
maximizing assignments. Their lifts give the exterior changes, the fresh
marks and the exact change in value. Integer combinations preserve all
three identities, and no variation changes any retired port.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual TriangleFree.ParitySystem
open scoped Classical
noncomputable section

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

private theorem turn_assignment {T : Domain n m} {F : Table n m ℝ} {X : Assignment n m}
    (peak : ∀ v, MaxWord (T v) (F v) (X v)) {p q : Port n m} (link : Link T F X p q) :
    ∃ U : Assignment n m, (∀ v, MaxWord (T v) (F v) (U v)) ∧
      ∀ r : Port n m, (portSign X p • unit p + portSign X q • unit q) r =
        (if U r.1 r.2 then 1 else 0) - (if X r.1 r.2 then 1 else 0) := by
  refine ⟨ParitySystem.read (flip (pack X) (finProdFinEquiv p) (finProdFinEquiv q)), ?_, ?_⟩
  · obtain ⟨v,i⟩ := p
    obtain ⟨u,j⟩ := q
    obtain ⟨eq,turn⟩ := link
    change v = u at eq
    subst u
    intro w
    by_cases hw : w = v
    · subst w
      rw [flip_at, read_pack]
      exact turn.2
    rw [flip_elsewhere _ hw, read_pack]
    exact peak w
  · intro r
    have ne := link.ne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hp : r = p
    · subst r
      cases h : X p.1 p.2 <;> simp [ParitySystem.read, pack, flip, unit, portSign, dir, ne, h]
    by_cases hq : r = q
    · subst r
      cases h : X q.1 q.2 <;> simp [ParitySystem.read, pack, flip, unit, portSign, dir, hp, h]
    simp [ParitySystem.read, pack, flip, unit, hp, hq]

theorem erased_of_mem {X : Assignment n m} (mem : ∀ v, X v ∈ B.dom v) (i : Fin B.k) :
    X (B.C.right i).1 (B.C.right i).2 = false := by
  obtain ⟨Y, _, eq⟩ := Finset.mem_image.mp (mem (B.C.right i).1)
  rw [← eq]
  exact B.C.first_project_erased B.word B.same (fun _ => Y) i

private theorem outerFlow_add (z y : Port n m → ℤ) :
    B.outerFlow (z + y) = B.outerFlow z + B.outerFlow y := by
  funext j
  simp only [outerFlow, Pi.add_apply]
  split <;> simp

private theorem outerFlow_scale (c : ℤ) (z : Port n m → ℤ) :
    B.outerFlow (c • z) = c • B.outerFlow z := by
  funext j
  simp only [outerFlow, Pi.smul_apply]
  split <;> simp

/-- All signed combinations of turns lift at their exact value. -/
theorem post_variation (σ : Port n m → ℝ) (fee : ℝ) {X : Assignment n m}
    (peak : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (X v))
    {z : Port n m → ℤ} (hz : Variation (Link B.dom (B.adjusted σ fee) X) (portSign X) z) :
    (FirstCut.step B.C S G B.word).Post (B.outerFlow z) (fun i => z (B.C.left i))
      (-price σ z - fee * ∑ i, (z (B.C.left i) : ℝ)) ∧ ∀ i, z (B.C.right i) = 0 := by
  induction hz with
  | zero =>
    have zero : B.outerFlow 0 = 0 := by funext j; simp [outerFlow]
    rw [zero, show -price σ 0 - fee * ∑ i, ((0 : Port n m → ℤ) (B.C.left i) : ℝ) = 0 by
      simp [price]]
    exact ⟨.zero, fun _ => rfl⟩
  | turn link =>
    obtain ⟨U,hu,change⟩ := turn_assignment peak link
    refine ⟨B.post_pair σ fee hu peak _ change, fun i => ?_⟩
    rw [change, B.erased_of_mem (fun v => (hu v).1), B.erased_of_mem (fun v => (peak v).1)]
    simp
  | @add x y _ _ hx hy =>
    refine ⟨?_, by simp [hx.2, hy.2]⟩
    rw [B.outerFlow_add, show -price σ (x+y) - fee * ∑ i, ((x+y) (B.C.left i) : ℝ) =
      (-price σ x - fee * ∑ i, (x (B.C.left i) : ℝ)) +
        (-price σ y - fee * ∑ i, (y (B.C.left i) : ℝ)) by
      simp only [price, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
      ring]
    exact hx.1.add hy.1
  | @scale x c _ hx =>
    refine ⟨?_, by simp [hx.2]⟩
    rw [B.outerFlow_scale, show -price σ (c • x) - fee * ∑ i, ((c • x) (B.C.left i) : ℝ) =
      c • (-price σ x - fee * ∑ i, (x (B.C.left i) : ℝ)) by
      simp only [price, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum,
        zsmul_eq_mul]
      ring]
    exact hx.1.scale c

end
end TriangleFree.Search.FirstCycle
