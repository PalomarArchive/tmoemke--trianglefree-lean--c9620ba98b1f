-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackTip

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

include trace

theorem inactive_hub (inside : v ∈ T) (off : ¬ trackHub H e.val v)
    (A : Finset (Fin m)) (b : Fin 2) :
    Trails.net D.src D.dst A {trackPort v b} = 0 := by
  rw [D.ends]
  apply sum_eq_zero
  intro j _
  unfold trackPort
  split
  · rw [trace.left v inside]
    exact hubTerm_miss (by simpa only [trackHub,mem_insert,mem_singleton] using off)
  exact trace.right v inside j

omit trace [Fintype β] in
theorem no_tip (P : Model H β) (e : Fin m) (inside : v ∈ T) (X : Word m) :
    P.trackTips T e v X = 0 := by
  have side (u : Fin n) : (P.fan T X e u).filter (fun K => tipId e K = v) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun K hk => ?_
    obtain ⟨hl,eq⟩ := mem_filter.mp hk
    obtain ⟨_,w,hout,_,_,_,F,_⟩ := mem_fan.mp hl
    rw [F.tip_id] at eq
    exact hout (eq.symm ▸ inside)
  rw [trackTips,Model.tips,side,side,card_empty,add_zero]

include same c in
theorem unseen_net (out : v ∉ T)
    (miss : v ∉ G.centers M (reported x) (P.bookSites T (.inl e)) ∅)
    (A : Finset (Fin m)) (b : Fin 2) :
    Trails.net D.src D.dst A {trackPort v b} = 0 := by
  rw [D.ends]
  apply sum_eq_zero
  intro j _
  rw [trace.tips v out,tipTerm]
  split
  · rename_i h
    have away := J.tipSlot_off (M := M) same e out (show x ⊆ x from Subset.rfl) c.legal miss
      (trackAt ι j) (mem_image_of_mem _ h)
    simp [LocalTurn.selected,away]
  rfl

omit trace in
include same plan l ev in
theorem unseen_tips (out : v ∉ T)
    (miss : v ∉ G.centers M (reported x) (P.bookSites T (.inl e)) ∅)
    (A : Finset (Fin m)) (D : BookTrack n m) :
    P.trackTips T e.val v (blend (M ∘ ι) (reported x ∘ ι) D.index A) =
      P.trackTips T e.val v (M ∘ ι) := by
  apply Nat.cast_injective (R := ℚ)
  rw [trackTips,trackTips,← plan.tip_incidence l ev e.property out,
    ← plan.tip_incidence l ev e.property out]
  refine sum_congr rfl fun j hj => ?_
  rw [Graph.incidence,same]
  split
  · rename_i hit
    have eq : M (ι j) = reported x (ι j) := by
      by_contra ne
      apply miss
      apply spoke_center same e out hj hit
      cases a : M (ι j) <;> cases b : reported x (ι j) <;> simp [a,b] at ne ⊢
    simp [blend,eq]
  simp

include inj same plan l ev read hm c ok

theorem outside {B : Word (n+n)} (ref : P.Labels T e.val (M ∘ ι) B)
    (eq : J.row Z e = ParitySites.project (projectAt H e.val) B) :
    D.Outside P T e.val (M ∘ ι) (reported x ∘ ι) B := by
  intro i off A
  obtain ⟨hu,hv⟩ := not_or.mp off
  have old : (∑ b, (B (trackPort i b)).toNat) = P.trackTips T e.val i (M ∘ ι) := by
    rw [Fin.sum_univ_two,← show Tag.units (Fin.append id id) B i =
      (B (trackPort i 0)).toNat + (B (trackPort i 1)).toNat from Tag.units_pair B i]
    exact ref.2.2 i hu hv
  by_cases inside : i ∈ T
  · refine ⟨fun b => B (trackPort i b),?_,?_⟩
    · rw [old,no_tip P _ inside,no_tip P _ inside]
    intro b
    rw [trace.inactive_hub inside off,Int.cast_zero,sub_self]
  by_cases seen : i ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅
  · obtain ⟨W,hw,par⟩ := trace.seen_tip inj same plan l ev read hm c ok inside seen A
    refine ⟨W,hw,?_⟩
    intro b
    have bits : J.tipBits Z e i b = B (trackPort i b) := by
      change J.row Z e (trackPort i b) = _
      rw [eq,track_off B off]
    rw [← bits]
    exact par b
  refine ⟨fun b => B (trackPort i b),?_,?_⟩
  · rw [old,unseen_tips same plan l ev inside seen]
  intro b
  rw [trace.unseen_net same c inside seen,Int.cast_zero,sub_self]

theorem signal (p : Fin (n+n)) :
    J.treeSignal ι R Z x e p = (Trails.net D.src D.dst D.labels {p} : ℚ) := by
  have tip (i) (out : i ∉ T) (b : Fin 2) :
      J.treeSignal ι R Z x e (tipPos i b) =
        (Trails.net D.src D.dst D.labels {trackPort i b} : ℚ) := by
    rw [J.tree_tip ι R Z x e i out b]
    by_cases seen : i ∈ G.centers M (reported x) (P.bookSites T (.inl e)) ∅
    · exact trace.seen_net inj same plan l ev read hm c ok out seen b
    rw [trace.unseen_net same c out seen,J.tipSlot_zero R Z same e out
      (show x ⊆ x from Subset.rfl) c.legal seen]
    simp
  refine Fin.addCases ?_ ?_ p
  · intro i
    by_cases hi : i ∈ T
    · rw [J.tree_left ι R Z x e i hi,D.full,Int.cast_sum]
      exact sum_congr rfl fun j _ => congrArg Int.cast (trace.left i hi j).symm
    exact tip i hi 0
  intro i
  by_cases hi : i ∈ T
  · rw [J.tree_right ι R Z x e i hi,D.full,show Fin.natAdd n i = secondPort i from rfl,sum_eq_zero (fun j _ => trace.right i hi j),
      Int.cast_zero]
  exact tip i hi 1

end Traces
end TriangleFree.Forest.Model.BookGates
