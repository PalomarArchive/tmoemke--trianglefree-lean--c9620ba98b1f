-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCombineBase
public import TriangleFree.TurnBlockSum

@[expose] public section

/-! The terminal stars have the prescribed unit bound and exact totals.
Thus the three remaining equations on book pins are necessary and
sufficient for the physical stars of the first copy. -/
namespace TriangleFree.Forest.Stage.Assembly.Copy
open Graph Finset Wiring Query
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (BookPath.terminal B).State} {M : Word A.edges}
    (F : Copy A B rep D Z L Y) {R : A.graph.TurnRule M}
    {firstIncidence : Transcript n A.edges → D.Pin → ℚ}
    (p : BookPath A B r rep)
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y)
    (hm : A.graph.Feasible M)
    (same : ∀ i j x, firstIncidence x (F.pin ⟨i,j⟩) = BookPath.incidence rep R Y x i j)

include p ref hm same

theorem open_stars_iff :
    R.OpenStars D firstIncidence Z ↔ F.ReducedStars R firstIncidence := by
  have totals {v : Fin n} {x z : Transcript n A.edges}
      (c : A.graph.Completed M ∅ {v} x z) (ok : A.graph.Admissible M z) :=
    F.sum_pins_iff p v (firstIncidence x)
      (fun i => (R.signs x v false (Fin.castAdd 2 i) : ℚ)) (by
        have hv : v ∈ A.graph.centers M (reported x) ∅ {v} :=
          mem_union_left _ (mem_union_right _ (mem_singleton_self _))
        refine Eq.trans ?_ (p.terminal_total R ref hm c ok hv)
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        exact if_congr Iff.rfl (same i j x) rfl)
  have changes {v : Fin n} {x z : Transcript n A.edges}
      (c : A.graph.Completed M ∅ {v} x z) (ok : A.graph.Admissible M z) :
      ((∑ q ∈ univ.filter (fun q : D.Pin => D.outlet q = some v),
        (if D.pinBit Z q then -1 else 1) * |firstIncidence x q|) =
          A.graph.degree (reported x) v - A.graph.degree M v) ↔
      (∑ q ∈ univ.filter (fun q : D.Pin => D.outlet q = some v ∧ q.1 ∉ Set.range F.gate),
        (if D.pinBit Z q then -1 else 1) * |firstIncidence x q|) =
        ∑ i ∈ (univ.image rep.edge)ᶜ, diff (A.graph.slots (A.graph.double M) false v)
          (starSlots (answer x v) false) (Fin.castAdd 2 i) := by
    rw [← star_delta c ok]
    apply F.sum_pins_iff p v _ (fun i => diff (A.graph.slots (A.graph.double M) false v)
      (starSlots (answer x v) false) (Fin.castAdd 2 i))
    have hv : v ∈ A.graph.centers M (reported x) ∅ {v} :=
      mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    refine Eq.trans ?_ (p.terminal_changes R ref hm c ok hv)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    refine if_congr Iff.rfl ?_ rfl
    exact congrArg₂ (fun (b : Bool) (t : ℚ) => (if b = true then (-1 : ℚ) else 1) * |t|)
      (F.pin_bit ⟨i,j⟩) (same i j x)
  constructor
  · intro h
    exact ⟨fun c ok q hit _ => h.unit c ok q hit,
      fun c ok => (totals c ok).mp (h.balanced c ok),
      fun c ok => (changes c ok).mp (h.changes c ok)⟩
  intro h
  refine ⟨?_,fun c ok => (totals c ok).mpr (h.total c ok),
    fun c ok => (changes c ok).mpr (h.changes c ok)⟩
  intro v x z c ok q hit
  by_cases copy : q.1 ∈ Set.range F.gate
  · obtain ⟨⟨i,j⟩,rfl⟩ := (F.pin_range q).mpr copy
    rw [F.pin_loc,Option.some.injEq] at hit
    rw [same]
    have hv : v ∈ A.graph.centers M (reported x) ∅ {v} :=
      mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    exact p.terminal_unit R ref hm c ok hv i j hit
  exact h.unit c ok q hit copy

theorem open_stars (reduced : F.ReducedStars R firstIncidence) :
    R.OpenStars D firstIncidence Z :=
  (F.open_stars_iff p ref hm same).mpr reduced

end TriangleFree.Forest.Stage.Assembly.Copy
