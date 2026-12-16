-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanPick
public import TriangleFree.SpanSpokes

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates.Reads
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T : Finset (Fin n)} {own : Fin k → Fin n}
    {M : Word m} {ι : Fin k → Fin m} {U V : Finset (Fin n)} {d : Fin k}
    {x z : Transcript n m} {J : P.BookGates T own a b} {Z : J.panel.State}
    (read : J.Reads (M ∘ ι) Z) (R : G.TurnRule M)
    (inj : Function.Injective ι) (same : ∀ i, H.edge i = G.edge (ι i))
    (plan : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (e : ↥(P.treeEdges T)) (out : v ∉ T)
    (hm : G.Feasible M) (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : v ∈ G.centers M (reported x) U V)

include read out in
theorem tipBits_sum :
    (∑ j, bit (J.tipBits Z e v j)) =
      (tips e.val v (P.fan T (M ∘ ι) e.val (H.edge e.val).1)
        (P.fan T (M ∘ ι) e.val (H.edge e.val).2) : ℚ) := by
  rw [← read.tip_count e out,Tag.units_pair,Fin.sum_univ_two,Nat.cast_add]
  simp only [tipBits,tipPos_zero,tipPos_one,row,Graph.Visible.bit_nat]

include read inj same plan l ev out

theorem tipSlot_count : (∑ j, (J.tipBits Z e v j).toNat) =
    (picked (G.slots (G.double M) false v) ∩ J.tipGroup ι e).card := by
  exact span_count inj same ((read.tipBits_sum e out).trans
    (plan.tip_incidence l ev e.property out (M ∘ ι)).symm)

include hm c ok hv

theorem tipSlot_unit (j : Fin 2) : J.tipSlot ι R Z x e v j ≠ 0 → |J.tipSlot ι R Z x e v j| = 1 :=
  (span_block R inj hm c ok hv (read.tipSlot_count inj same plan l ev e out)).1 j

theorem tipSlot_total : (∑ j, J.tipSlot ι R Z x e v j) =
    ∑ i ∈ P.bookSpokes T (fun _ => true) e.val, (R.signs x v false (Fin.castAdd 2 (ι i)) : ℚ) :=
  (span_block R inj hm c ok hv (read.tipSlot_count inj same plan l ev e out)).2.1

theorem tipSlot_changes : (∑ j, sign (J.tipBits Z e v) j * |J.tipSlot ι R Z x e v j|) =
    ∑ i ∈ P.bookSpokes T (fun _ => true) e.val, diff (G.slots (G.double M) false v)
      (starSlots (answer x v) false) (Fin.castAdd 2 (ι i)) :=
  (span_block R inj hm c ok hv (read.tipSlot_count inj same plan l ev e out)).2.2

end TriangleFree.Forest.Model.BookGates.Reads
