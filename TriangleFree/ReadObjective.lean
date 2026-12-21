-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadEdge
public import TriangleFree.ReadCancel

@[expose] public section

namespace TriangleFree.Graph
open Visible Query Query.Probe Finset
open scoped Classical
variable {n m k d : ℕ} (G : Graph n m) {M N : Word m}
    {U V : Finset (Fin n)} {s z : Record (Fin n) (Star m)}

variable {ι : Type} [Fintype ι] {L : Law (Fin n) (Star m) k} {w : Vec m}
    (hm : G.Feasible M) (sound : Sound (G.starSpec (G.Screen M)) L)
    (hk : 462 ≤ k) (B C : ι → Finset (Fin n)) (bd : ∀ i, 77 * (B i).card + 25 * (C i).card ≤ 154)
    (a : ι → Vec m) (total : ∀ e, ∑ i, a i e = w e)
    (cover : ∀ i e, a i e ≠ 0 → (G.edge e).1 ∈ B i ∪ C i ∨ (G.edge e).2 ∈ B i ∪ C i)

include hm sound hk bd total cover

theorem chart_linear :
    dot w (gain (G.starSpec (G.Screen M)) M L.mass) =
      ∑ i, (G.chart M (B i) (C i) 154).act (fun x => ∑ e, a i e *
        (bit (reported x e) - bit (M e))) L.mass ∅ := by
  let t (i : ι) := G.chart M (B i) (C i) 154
  let f (i : ι) (e : Fin m) (x : Record (Fin n) (Star m)) :=
    a i e * (bit (reported x e) - bit (M e))
  have edge (i : ι) (e : Fin m) :
      a i e * gain (G.starSpec (G.Screen M)) M L.mass e = (t i).act (f i e) L.mass ∅ := by
    by_cases zero : a i e = 0
    · rw [act_split]
      simp only [f,zero,zero_mul,mul_zero,sum_const_zero]
    rw [← G.chart_edge hm sound hk (bd i) e (cover i e zero),act_split,act_split (t i) (f i e),mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  calc
    _ = ∑ e, ∑ i, a i e * gain (G.starSpec (G.Screen M)) M L.mass e := by
        simp only [dot,← sum_mul,total]
    _ = ∑ i, ∑ e, (t i).act (f i e) L.mass ∅ := by simp only [edge]; rw [sum_comm]
    _ = _ := sum_congr rfl fun i _ => payoff_sum (t i) (f i) L ∅

/-- Distribute each original coefficient once across charts seeing an
endpoint. Any later reassignment and transfers need only cancel between
the two affected charts on a common positive record. -/
theorem chart_pays (credit : ι → Record (Fin n) (Star m) → ℚ)
    (transfer : ι → ι → Record (Fin n) (Star m) → ℚ)
    (localBound : ∀ z, z.card ≤ 308 → 0 < L.mass z → ∀ i x,
      G.Completed M (B i) (C i) x z →
      (∑ e, a i e * (bit (reported x e) - bit (M e))) + ∑ j, transfer i j x ≤ credit i x)
    (paired : ∀ z, z.card ≤ 308 → 0 < L.mass z → ∀ i j x y,
      G.Completed M (B i) (C i) x z → G.Completed M (B j) (C j) y z →
      transfer i j x = -transfer j i y) :
    dot w (gain (G.starSpec (G.Screen M)) M L.mass) ≤
      ∑ i, (G.chart M (B i) (C i) 154).act (credit i) L.mass ∅ := by
  rw [G.chart_linear hm sound hk B C bd a total cover]
  apply cancel_payments L _ (fun i => G.chart_depth M (B i) (C i) 154) (by omega) _ _ transfer
  · intro z hz pos i x rep
    have := bd i
    exact localBound z hz pos i x (G.chart_complete hm sound (by omega) pos (by omega) rep)
  intro z hz pos i j x y rx ry
  have := bd i
  have := bd j
  exact paired z hz pos i j x y (G.chart_complete hm sound (by omega) pos (by omega) rx)
    (G.chart_complete hm sound (by omega) pos (by omega) ry)

end TriangleFree.Graph
