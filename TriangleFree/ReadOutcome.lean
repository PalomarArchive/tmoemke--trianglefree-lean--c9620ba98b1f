-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadWitness

@[expose] public section

/-! The remaining pointwise construction can be performed before the
budget or a law is chosen. Only single records and pairs of compatible
local records occur in the gate and payment tests. -/
namespace TriangleFree.Graph
open Query Forest Finset
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {M : Word m}

def PointwiseBooks (G : Graph n m) (M : Word m) : Prop :=
  ∀ (w : Vec m) (T : Finset G.Page) (B : Stage n) (r : ℕ)
    (rep : (Model.mk (vacuous n) T w).Replacement B.model),
    T.Nonempty → (Model.mk (vacuous n) T w).Ready → G.PricedForest M w T →
    Stage.BookPath (Stage.atGraph G w T) B r rep →
      ∃ (g j : ℕ) (D : G.ChartPlan M w g j), D.Consistent ∧ ∀ i, D.Local i

theorem PointwiseBooks.compares (h : G.PointwiseBooks M) (hm : G.Feasible M)
    (hk : 3391 ≤ k) : G.ComparesBooks M k 1130 (by omega) := by
  intro w T B r rep _ ne ready forest path L sound
  obtain ⟨_,_,_,ok,localData⟩ := h w T B r rep ne ready forest path
  exact ok.certificate hm sound hk _ localData

theorem PointwiseBooks.exact (h : G.PointwiseBooks M) (hm : G.Feasible M)
    (hk : 3391 ≤ k) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) :=
  exact_from_books hm (by omega) (h.compares hm hk)

end TriangleFree.Graph
