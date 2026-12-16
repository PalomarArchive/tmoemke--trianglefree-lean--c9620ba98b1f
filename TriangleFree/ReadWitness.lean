-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadConvert
public import TriangleFree.ReadAffine

@[expose] public section

namespace TriangleFree.Graph.ChartPlan
open Query Query.Probe Finset TriangleFree.Dual
open scoped Classical
variable {n m k g r : ℕ} {G : Graph n m} {M : Word m} {w : Vec m}
    {L : Law (Fin n) (Star m) k} {D : G.ChartPlan M w g r}
    (ok : D.Consistent) (hm : G.Feasible M)
    (sound : Sound (G.starSpec (G.Screen M)) L) (hk : 3391 ≤ k)

include ok hm sound hk
variable (budget : 3*1130 < k)

theorem Consistent.supply [Nonempty (Fin g)] {v : Fin g} (h : D.Local v) :
    ((ok.readers hm sound hk).observe budget).Witness D.S D.A D.F (D.price L) v ∨
    PairMass.AffineGate D.W D.S D.A D.F ((ok.readers hm sound hk).observe budget).length
      (D.price L) v := by
  let P := (ok.readers hm sound hk).observe budget
  have pos (x) (hx : 0 < P.mass v x) : D.Valid v x := ok.valid hm sound hk budget hx
  have avg := ok.price_eq hm sound hk budget v
  cases h with
  | two seen allowed dom p score Y valid balanced size pays =>
    refine .inl (P.twoWitness (a := v) seen allowed dom p score (D.feasible.1 v) Y
      (fun x hx => valid x (pos x hx)) (fun x hx => balanced x (pos x hx))
      (fun x hx => size x (pos x hx)) (avg.le.trans ?_))
    apply sum_le_sum
    intro x _
    rcases (P.nonneg v x).eq_or_lt with zero|positive
    · change P.mass v x * _ ≤ P.mass v x * _
      rw [← zero,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (pays x (pos x positive)) positive.le
  | trails seen works =>
    refine .inl ⟨v,D.credit v,seen,avg.le,?_⟩
    intro x hx L lam
    obtain ⟨_,I,f,h,eq,valid⟩ := works x (pos x hx)
    obtain ⟨μ,nn,cuts,lower⟩ := valid.masses lam
    refine ⟨μ,nn,?_,lower⟩
    intro T ht
    rw [cuts T ht]
    change _ = |∑ i ∈ T, D.signal v x (v,i)|
    simp only [eq]
  | affine p b changes score seen pays =>
    exact .inr (P.affine_local (a := v) p b changes score seen (D.credit v) avg.le
      (fun x hx => pays x (pos x hx)))

theorem Consistent.certificate (localData : ∀ i, D.Local i) :
    Nonempty (G.BookComparison M w L 1130 budget) := by
  let := D.inhabited
  exact ⟨{ gates := g
           arity := r
           W := D.W
           S := D.S
           F := D.F
           A := D.A
           exchange := D.exchange
           feasible := D.feasible
           optimal := D.optimal
           C := Fin g
           Ω := Transcript n m
           readers := ok.readers hm sound hk
           price := D.price L
           data := fun i => ok.supply hm sound hk budget (localData i)
           pays := ok.total_bound hm sound hk }⟩

end TriangleFree.Graph.ChartPlan
