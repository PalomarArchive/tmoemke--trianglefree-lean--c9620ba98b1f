-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCopyPinBase

@[expose] public section

namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring
open scoped Classical
variable {n : ℕ} {A B : Stage n} {rep : A.model.Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (separated B.graph B.model.T B.model.w).State}
    (F : Copy A B rep D Z L Y)

/-- Split the open pins at a vertex into the earlier book gates and
the copied terminal gates, counting each terminal position once. -/
theorem sum_pins (v : Fin n) (a : D.Pin → ℚ) :
    (∑ q ∈ univ.filter (fun q => D.outlet q = some v), a q) =
      (∑ q ∈ univ.filter (fun q => D.outlet q = some v ∧ q.1 ∉ Set.range F.gate), a q) +
      ∑ i, ∑ j ∈ univ.filter (fun j => (separatedTile B.graph B.model.T B.model.w i).loc j = v),
        a (F.pin ⟨i,j⟩) := by
  let S := univ.filter (fun q => D.outlet q = some v)
  have copy : S.filter (fun q => q.1 ∈ Set.range F.gate) =
      (univ.filter (fun p => D.outlet (F.pin p) = some v)).image F.pin := by
    ext q
    simp only [S,mem_filter,mem_univ,true_and,← F.pin_range,mem_image]
    constructor
    · rintro ⟨hit,p,rfl⟩
      exact ⟨p,hit,rfl⟩
    rintro ⟨p,hit,rfl⟩
    exact ⟨hit,p,rfl⟩
  rw [← sum_filter_add_sum_filter_not S (fun q => q.1 ∈ Set.range F.gate) a,
    add_comm,copy,sum_image F.pin_inj.injOn]
  congr 1
  · unfold S
    rw [filter_filter]
  rw [sum_filter,Fintype.sum_sigma]
  simp only [F.pin_loc,Option.some.injEq,sum_filter]
  rfl

end TriangleFree.Forest.Stage.Assembly.Copy
