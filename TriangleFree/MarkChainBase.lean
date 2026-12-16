-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnRule
public import TriangleFree.BookDelete

@[expose] public section

namespace TriangleFree.Graph
open Finset Signs
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k}
    {ι : Fin k → Fin m} {M : Word m} {D : Finset (Fin k)}

/-- A local prescription is indexed by the original component.
Only incidences deleted at this step can be used. -/
structure StepRule (H : Graph n k) (ι : Fin k → Fin m) (M : Word m)
    (D : Finset (Fin k)) where
  pair : TurnKey n m → Fin n → Fin k → Fin k → Prop
  pairs : ∀ K v, Prescription (pair K v)
  valid : ∀ K v i j, pair K v i j → ι i ∈ K.1 ∧
    ((H.edge i).1 = v ∨ (H.edge i).2 = v) ∧ M (ι i) ≠ reported K.2 (ι i) ∧
    M (ι j) = reported K.2 (ι i)
  uses : ∀ K v i j, pair K v i j → i ∈ D

theorem feasible_pull (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (ok : G.Feasible M) : H.Feasible (M ∘ ι) := by
  constructor
  · intro v
    apply le_trans _ (ok.1 v)
    calc
      H.degree (M ∘ ι) v =
          ∑ i ∈ univ.image ι, G.incidence v i * bit (M i) := by
        rw [sum_image inj.injOn]
        simp only [degree,value,incidence,same,Function.comp_apply]
      _ ≤ G.degree M v := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro i _ _
        unfold incidence bit
        split <;> split <;> simp
  intro i j k tri
  unfold Triangle at tri
  simp only [same] at tri
  exact ok.2 (ι i) (ι j) (ι k) tri

theorem Cut.feasible {F : Finset (Fin m)} {page : H.Page → G.Page}
    (cut : G.Cut F H ι page) (ok : G.Feasible M) : H.Feasible (M ∘ ι) :=
  feasible_pull cut.inj cut.same ok

end TriangleFree.Graph
