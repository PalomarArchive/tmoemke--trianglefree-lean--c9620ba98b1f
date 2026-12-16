-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCopyPin
public import TriangleFree.TurnTerminal
public import TriangleFree.TurnAuxOpen

@[expose] public section

/-! The physical star obligations left over after copying the separated
terminal panel are supported on precisely the edges deleted by books. -/
namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring Query
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (BookPath.terminal B).State} {M : Word A.edges}
    (F : Copy A B rep D Z L Y) (R : A.graph.TurnRule M)
    (firstIncidence : Transcript n A.edges → D.Pin → ℚ)

structure ReducedStars : Prop where
  unit : ∀ {v : Fin n} {x z}, A.graph.Completed M ∅ {v} x z → A.graph.Admissible M z →
    ∀ q : D.Pin, D.outlet q = some v → q.1 ∉ Set.range F.gate →
      firstIncidence x q ≠ 0 → |firstIncidence x q| = 1
  total : ∀ {v : Fin n} {x z}, A.graph.Completed M ∅ {v} x z → A.graph.Admissible M z →
    (∑ q ∈ univ.filter (fun q : D.Pin => D.outlet q = some v ∧ q.1 ∉ Set.range F.gate),
      firstIncidence x q) =
      ∑ i ∈ (univ.image rep.edge)ᶜ, (R.signs x v false (Fin.castAdd 2 i) : ℚ)
  changes : ∀ {v : Fin n} {x z}, A.graph.Completed M ∅ {v} x z → A.graph.Admissible M z →
    (∑ q ∈ univ.filter (fun q : D.Pin => D.outlet q = some v ∧ q.1 ∉ Set.range F.gate),
      (if D.pinBit Z q then -1 else 1) * |firstIncidence x q|) =
      ∑ i ∈ (univ.image rep.edge)ᶜ, diff (A.graph.slots (A.graph.double M) false v)
        (starSlots (answer x v) false) (Fin.castAdd 2 i)

theorem star_delta {v : Fin n} {x z : Transcript n A.edges}
    (c : A.graph.Completed M ∅ {v} x z) (ok : A.graph.Admissible M z) :
    (∑ i : Fin A.edges, diff (A.graph.slots (A.graph.double M) false v)
      (starSlots (answer x v) false) (Fin.castAdd 2 i)) =
      A.graph.degree (reported x) v - A.graph.degree M v := by
  have hv : v ∈ A.graph.centers M (reported x) ∅ {v} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  rw [Graph.degree,Graph.degree,value,value,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [diff,A.graph.star_old,A.graph.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),
    Graph.incidence]
  split <;> simp

/-- Cancellation is exact for any statistic with the prescribed
terminal sum, since the path maps distinct surviving edges distinctly. -/
theorem sum_pins_iff (p : BookPath A B r rep) (v : Fin n) (a : D.Pin → ℚ)
    (t : Fin A.edges → ℚ)
    (tail : (∑ i, ∑ j, if (separatedTile B.graph B.model.T B.model.w i).loc j = v
      then a (F.pin ⟨i,j⟩) else 0) = ∑ e, t (rep.edge e)) :
    ((∑ q ∈ univ.filter (fun q => D.outlet q = some v), a q) = ∑ e, t e) ↔
      (∑ q ∈ univ.filter (fun q => D.outlet q = some v ∧ q.1 ∉ Set.range F.gate), a q) =
        ∑ e ∈ (univ.image rep.edge)ᶜ, t e := by
  rw [F.sum_pins,← (univ.image rep.edge).sum_compl_add_sum t,
    sum_image p.coordinates.1.injOn,← tail]
  simp only [sum_filter,add_left_inj]

end TriangleFree.Forest.Stage.Assembly.Copy
