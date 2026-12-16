-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackPhysical
public import TriangleFree.SpanJoint

@[expose] public section

namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {S T U V : Finset (Fin n)} {own : Fin m → Fin n}
    {M : Word k} {ι : Fin m → Fin k} {d : Fin m} {x z : Transcript n k}
    {R : G.TurnRule M} {J : P.BookGates T own a b} {Z : J.panel.State}
    {e : ↥(P.treeEdges T)} {D : BookTrack n m}

namespace Traces
variable (trace : J.Traces ι R Z x e D) (inj : Function.Injective ι)
    (same : ∀ i, H.edge i = G.edge (ι i)) (plan : P.HubPlan S T a b d own)
    (l : P.Laws) (ev : P.EvenExchange) (read : J.Reads (M ∘ ι) Z) (hm : G.Feasible M)
    (c : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (ok : G.Admissible M z)


theorem extend_tags (D : BookTrack n m) (inj : Function.Injective ι) (i : Fin m) :
    ∃ t : Fin (k+2) → Fin m, ∀ j, t (trackAt ι j) = D.index j :=
  ⟨Function.extend (trackAt ι) D.index (fun _ => i),fun j => (trackAt_inj inj).extend_apply _ _ j⟩

include trace inj same plan l ev read hm c ok

theorem seen_tip (out : v ∉ T)
    (hv : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅) (A : Finset (Fin m)) :
    ∃ W : Word 2, (∑ b, (W b).toNat) =
        P.trackTips T e.val v (blend (M ∘ ι) (reported x ∘ ι) D.index A) ∧
      ∀ b, ((W b).toNat : ZMod 2) - (J.tipBits Z e v b).toNat =
        ((Trails.net D.src D.dst A {trackPort v b} : ℤ) : ZMod 2) := by
  let : Nonempty (Fin m) := ⟨e.val⟩
  obtain ⟨t,idx⟩ := extend_tags D inj e.val
  have turn := (R.motion hm c ok hv false).1
  obtain ⟨W,eq,par⟩ := turn.selected_hybrid (read.tipSlot_count inj same plan l ev e out)
    t (trace.tip_pairs out t idx) A
  refine ⟨W,?_,fun b => by rw [trace.tip_sum inj out b t idx]; exact par b⟩
  have group : J.tipGroup ι e = (P.bookSpokes T (fun _ => true) e.val).image (trackAt ι) := rfl
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_sum,sum_congr rfl (fun i _ => (Graph.Visible.bit_nat (W i)).symm),eq,
    group,sum_image (trackAt_inj inj).injOn,trackTips,← plan.tip_incidence l ev e.property out]
  refine sum_congr rfl fun j _ => ?_
  rw [blend,idx,trackAt,G.star_old,G.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),
    Graph.incidence,same,blend]
  split_ifs <;> simp [bit]

theorem seen_net (out : v ∉ T)
    (hv : v ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅) (b : Fin 2) :
    -J.tipSlot ι R Z x e v b =
      (Trails.net D.src D.dst D.labels {trackPort v b} : ℚ) := by
  obtain ⟨t,idx⟩ := extend_tags D inj e.val
  rw [trace.tip_sum inj out b t idx]
  have mem (i) (hi : i ∈ J.tipGroup ι e) : t i ∈ D.labels := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    change t (trackAt ι j) ∈ D.labels
    rw [idx]
    exact mem_image_of_mem _ (mem_univ _)
  rw [sum_congr rfl (fun i hi => ite_eq_left (mem i hi))]
  exact ((R.motion hm c ok hv false).1.selected_signal
    (read.tipSlot_count inj same plan l ev e out) b).symm

end Traces
end TriangleFree.Forest.Model.BookGates
