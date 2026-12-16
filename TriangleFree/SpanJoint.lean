-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanBase
public import TriangleFree.WireTreePrice

@[expose] public section

/-! A book reader may omit a tip entirely. In that case the book
reader and the physical reader both have zero exits at those ports. -/
namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring LocalTurn Query
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b v : Fin n} {T : Finset (Fin n)} {own : Fin k → Fin n}
    {M : Word m} {ι : Fin k → Fin m} {x y z : Transcript n m}

theorem spoke_center (same : ∀ i, H.edge i = G.edge (ι i)) (e : ↥(P.treeEdges T))
    (out : v ∉ T) {i : Fin k} (mem : i ∈ P.bookSpokes T (fun _ => true) e.val)
    (hit : (G.edge (ι i)).1 = v ∨ (G.edge (ι i)).2 = v)
    (on : M (ι i) = true ∨ reported z (ι i) = true) :
    v ∈ G.centers M (reported z) (P.bookSites T (.inl e)) ∅ := by
  obtain ⟨u,w,link,K,hk,rfl⟩ := mem_bookSpokes.mp mem
  obtain ⟨_,r,_,_,_,g,F,_⟩ := mem_fan.mp hk
  rw [F.spoke_id] at hit on
  have inside := ((link_treeEdges link (mem_treeEdges.mp e.property).1).mp e.property).1
  have hub : u ∈ P.bookSites T (.inl e) := by
    rcases link with lk|lk <;> simp [bookSites,lk]
  have sg : G.Links (ι g) u r := by
    have a := F.H.symm
    unfold Links at a ⊢
    rwa [← same]
  have ne : u ≠ v := fun eq => out (eq ▸ inside)
  have rv : r = v := by
    rcases sg with lk|lk <;> simpa only [lk,ne,false_or,or_false] using hit
  apply mem_union_right _
  refine mem_biUnion.mpr ⟨u,hub,G.mem_nearby.mpr ?_⟩
  rw [← rv,unionAdj,sg.paint,sg.paint]
  exact on

variable (J : P.BookGates T own a b) (R : G.TurnRule M) (Z : J.panel.State)
    (same : ∀ i, H.edge i = G.edge (ι i)) (e : ↥(P.treeEdges T)) (out : v ∉ T)

include same out in
theorem tipSlot_off (sub : x ⊆ z) (legal : G.starOK x)
    (away : v ∉ G.centers M (reported z) (P.bookSites T (.inl e)) ∅) :
    ∀ t ∈ J.tipGroup ι e, G.slots (G.double M) false v t =
      starSlots (answer x v) false t := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    rw [G.star_old,starSlots_ordinary]
    have old : (if (G.edge (ι i)).1 = v ∨ (G.edge (ι i)).2 = v then M (ι i) else false) = false := by
      split
      · exact Bool.eq_false_iff.mpr fun h => away (spoke_center same e out hi (by assumption) (.inl h))
      rfl
    rw [old]
    symm
    apply decide_eq_false
    intro m
    by_cases q : innerQuery x v
    · have h := answer_mem q
      exact away (spoke_center same e out hi (legal.1.incident _ _ h _ m)
        (.inr ((reported_iff _).mpr ⟨v,answer x v,sub h,m⟩)))
    simp [answer,q] at m

include same out in
theorem tipSlot_zero (sub : x ⊆ z) (legal : G.starOK x)
    (away : v ∉ G.centers M (reported z) (P.bookSites T (.inl e)) ∅) :
    J.tipSlot ι R Z x e v = 0 := by
  have off := J.tipSlot_off (M := M) same e out sub legal away
  funext j
  rw [tipSlot,TurnRule.slot,slotSignal]
  split
  · exact sum_eq_zero fun t ht => False.elim ((mem_filter.mp ht).2.1 (off t (mem_filter.mp ht).1))
  rfl

include same out in
theorem tipSlot_joint (ok : G.Admissible M z)
    (c : G.Completed M (P.bookSites T (.inl e)) ∅ x z) (d : G.Completed M ∅ {v} y z) :
    J.tipSlot ι R Z x e v = J.tipSlot ι R Z y e v := by
  by_cases seen : v ∈ G.centers M (reported z) (P.bookSites T (.inl e)) ∅
  · rw [c.stable] at seen
    have site : v ∈ G.centers M (reported y) ∅ {v} :=
      mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    rw [tipSlot,tipSlot,R.slot_joint ok c d seen site]
  rw [J.tipSlot_zero R Z same e out c.inside c.legal seen,
    J.tipSlot_zero R Z same e out d.inside d.legal seen]

theorem hubSlot_joint {u : ↥T} (ok : G.Admissible M z)
    (c : G.Completed M (P.bookSites T (.inr u)) ∅ x z) (d : G.Completed M ∅ {u.val} y z) :
    J.hubSlot ι R Z x u = J.hubSlot ι R Z y u := by
  have hx : u.val ∈ G.centers M (reported x) (P.bookSites T (.inr u)) ∅ :=
    mem_union_left _ (mem_union_left _ (mem_singleton_self _))
  have hy : u.val ∈ G.centers M (reported y) ∅ {u.val} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  rw [hubSlot,hubSlot,R.slot_joint ok c d hx hy]

end TriangleFree.Forest.Model.BookGates
