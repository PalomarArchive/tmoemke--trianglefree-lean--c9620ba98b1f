-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanHub
public import TriangleFree.SpanTip
public import TriangleFree.SpanPins
public import TriangleFree.FoldBase

@[expose] public section

/-! A physical reader need only complete its own star. Each removed
edge contributes exactly once at each end, including chords shared by
two books and leaves whose tip appears at several distinct books. -/
namespace TriangleFree.Forest.Model.BookGates.Reads
open Graph Finset Wiring LocalTurn Query Stage.Assembly.Copy
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T : Finset (Fin n)} {own : Fin k → Fin n}
    {M : Word m} {ι : Fin k → Fin m} {d : Fin k}
    {x z : Transcript n m} {J : P.BookGates T own a b} {Z : J.panel.State}
    (read : J.Reads (M ∘ ι) Z) (R : G.TurnRule M)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : G.Feasible M)

include read inj same plan l ev hm

theorem span_unit (c : G.Completed M ∅ {v} x z) (ok : G.Admissible M z)
    (q : J.panel.Pin) (hit : J.panel.outlet q = some v) :
    J.starSignal ι R Z x q ≠ 0 → |J.starSignal ι R Z x q| = 1 := by
  have hv : v ∈ G.centers M (reported x) ∅ {v} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  rcases J.grid.out_cases q hit with ⟨u,j,rfl,rfl⟩|⟨out,e,j,rfl⟩
  · rw [J.starSignal_hub]
    exact read.hubSlot_unit R inj same hm c ok hv j
  rw [J.starSignal_tip]
  exact read.tipSlot_unit R inj same plan l ev e out hm c ok hv j

theorem span_total (c : G.Completed M ∅ {v} x z) (ok : G.Admissible M z) :
    (∑ q ∈ univ.filter (fun q => J.panel.outlet q = some v), J.starSignal ι R Z x q) =
      ∑ i ∈ P.removed T, (R.signs x v false (Fin.castAdd 2 (ι i)) : ℚ) := by
  have hv : v ∈ G.centers M (reported x) ∅ {v} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  by_cases hit : v ∈ T
  · rw [J.grid.sum_out_hub ⟨v,hit⟩]
    refine Eq.trans ?_ (read.hubSlot_total (v := ⟨v,hit⟩) R inj same hm c ok hv)
    exact sum_congr rfl fun j _ => J.starSignal_hub ι R Z x _ j
  rw [J.grid.sum_out_tip hit]
  refine Eq.trans ?_ (plan.tip_partition l ev
    (fun i => (R.signs x v false (Fin.castAdd 2 (ι i)) : ℚ)) ?_)
  swap
  · intro i hl hr
    have miss : ¬((H.edge i).1 = v ∨ (H.edge i).2 = v) :=
      fun h => h.elim (fun h => hit (h ▸ hl)) (fun h => hit (h ▸ hr))
    have absent : G.slots (G.double M) false v (Fin.castAdd 2 (ι i)) =
        starSlots (answer x v) false (Fin.castAdd 2 (ι i)) := by
      rw [G.star_old,G.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),
        ← same,ite_eq_right miss,ite_eq_right miss]
    rw [(R.size c ok hv false _).2 absent,Int.cast_zero]
  refine sum_congr rfl fun e _ => Eq.trans ?_ (read.tipSlot_total R inj same plan l ev e hit hm c ok hv)
  exact sum_congr rfl fun j _ => J.starSignal_tip ι R Z x e v j

theorem span_changes (c : G.Completed M ∅ {v} x z) (ok : G.Admissible M z) :
    (∑ q ∈ univ.filter (fun q => J.panel.outlet q = some v),
      (if J.panel.pinBit Z q then -1 else 1) * |J.starSignal ι R Z x q|) =
      ∑ i ∈ P.removed T, diff (G.slots (G.double M) false v)
        (starSlots (answer x v) false) (Fin.castAdd 2 (ι i)) := by
  have hv : v ∈ G.centers M (reported x) ∅ {v} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  by_cases hit : v ∈ T
  · rw [J.grid.sum_out_hub ⟨v,hit⟩]
    refine Eq.trans ?_ (read.hubSlot_changes (v := ⟨v,hit⟩) R inj same hm c ok hv)
    refine sum_congr rfl fun j _ => ?_
    rw [J.starSignal_hub]
    rfl
  rw [J.grid.sum_out_tip hit]
  refine Eq.trans ?_ (plan.tip_partition l ev (fun i => diff (G.slots (G.double M) false v)
    (starSlots (answer x v) false) (Fin.castAdd 2 (ι i))) ?_)
  swap
  · intro i hl hr
    have miss : ¬((H.edge i).1 = v ∨ (H.edge i).2 = v) :=
      fun h => h.elim (fun h => hit (h ▸ hl)) (fun h => hit (h ▸ hr))
    rw [diff,G.star_old,G.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),
      ← same,ite_eq_right miss,ite_eq_right miss,sub_self]
  refine sum_congr rfl fun e _ => Eq.trans ?_ (read.tipSlot_changes R inj same plan l ev e hit hm c ok hv)
  refine sum_congr rfl fun j _ => ?_
  rw [J.starSignal_tip]
  rfl

theorem span_stars {b' : Books J.panel m} (sig : b'.starSignal = J.starSignal ι R Z) :
    b'.Stars R Z ι (P.removed T) (fun _ => True) := by
  constructor
  · intro v x z c ok q hit _
    rw [sig]
    exact read.span_unit R inj same plan l ev hm c ok q hit
  · intro v x z c ok
    simp only [sig,and_true]
    exact read.span_total R inj same plan l ev hm c ok
  intro v x z c ok
  simp only [sig,and_true]
  exact read.span_changes R inj same plan l ev hm c ok

end TriangleFree.Forest.Model.BookGates.Reads
