-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchBase

@[expose] public section

/-! Pruning a tip preserves all routes between surviving vertices.
For existence of a second tip we induct on the pruned tree, avoiding
its one vertex that can have lost a neighbor. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i p j q a b : Fin n} {U V : Finset (Fin n)}
    {W B L : ℚ} {e f : Fin m}

theorem Tip.adj (k : P.Tip U i p e) : P.Adj i p := ⟨e,k.link,k.good⟩

theorem Tip.off_route (k : P.Tip U i p e) (r : P.Route a b V W B L)
    (sub : V ⊆ U) (ha : a ≠ i) (hb : b ≠ i) : i ∉ V := by
  induction r with
  | point => simpa using ha.symm
  | @step a c b V W B L f h ht hn tail ih =>
    have sv : V ⊆ U := (insert_subset_iff.mp sub).2
    have hc : c ≠ i := by
      rintro rfl
      have ap := k.only a (insert_subset_iff.mp sub).1 ⟨_,h.symm,ht⟩
      cases tail with
      | point => exact hb rfl
      | @step c d _ V _ _ _ g l lt _ rest =>
        have dp := k.only d (sv (mem_insert_of_mem rest.first)) ⟨_,l,lt⟩
        exact hn (mem_insert.mpr (.inr ((ap.trans dp.symm).symm ▸ rest.first)))
    exact fun hi => ih sv hc hb ((mem_insert.mp hi).resolve_left ha.symm)

theorem Tree.prune (t : P.Tree U) (k : P.Tip U i p e) : P.Tree (U.erase i) := by
  intro a ha b hb
  obtain ⟨ai,hau⟩ := mem_erase.mp ha
  obtain ⟨bi,hbu⟩ := mem_erase.mp hb
  obtain ⟨V,sub,W,B,L,r⟩ := t a hau b hbu
  exact ⟨V,fun v hv => mem_erase.mpr ⟨fun eq => k.off_route r sub ai bi (eq ▸ hv),sub hv⟩,
    W,B,L,r⟩

theorem Tree.erase (t : P.Tree U) (_l : P.Laws) (k : P.Tip U i p e) :
    P.Tree (U.erase i) := t.prune k

theorem Tree.neighbor (t : P.Tree U) (ha : a ∈ U) (big : 1 < U.card) :
    ∃ b ∈ U, P.Adj a b := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp big
  obtain ⟨b,hb,ab⟩ : ∃ b ∈ U, a ≠ b := by
    by_cases h : a = u
    · exact ⟨v,hv,h.symm ▸ ne⟩
    · exact ⟨u,hu,h⟩
  obtain ⟨V,sub,W,B,L,r⟩ := t a ha b hb
  cases r with
  | point => exact (ab rfl).elim
  | step h ht _ tail => exact ⟨_,sub (mem_insert_of_mem tail.first),_,h,ht⟩

theorem Tree.tip (t : P.Tree U) (l : P.Laws) (big : 1 < U.card) :
    ∃ i p e, P.Tip U i p e := by
  obtain ⟨i,hi,only⟩ := l.forest U (card_pos.mp (by omega))
  obtain ⟨p,hp,e,h,ht⟩ := t.neighbor hi big
  exact ⟨i,p,e,hi,hp,h,ht,fun j hj aj => only j hj p hp aj.symm ⟨e,h.symm,ht⟩⟩

theorem Tip.parent_ne (a : P.Tip U i p e) (t : P.Tree U) (b : P.Tip U j q f)
    (ne : i ≠ j) (big : 2 < U.card) : p ≠ j := by
  rintro rfl
  have sm : 1 < (U.erase i).card := by rw [card_erase_of_mem a.mem]; omega
  obtain ⟨v,hv,g⟩ := (t.prune a).neighbor (mem_erase.mpr ⟨ne.symm,b.mem⟩) sm
  exact (mem_erase.mp hv).1 ((b.only v (mem_of_mem_erase hv) g).trans
    (b.only _ a.mem a.adj.symm).symm)

theorem Tree.other (t : P.Tree U) (l : P.Laws) (k : P.Tip U i p e) :
    ∃ j q f, j ≠ i ∧ P.Tip U j q f := by
  induction U using Finset.strongInductionOn generalizing i p e with
  | _ U ih =>
    by_cases big : 2 < U.card
    · have sm : 1 < (U.erase i).card := by rw [card_erase_of_mem k.mem]; omega
      have pr := t.prune k
      obtain ⟨a,b,f,h⟩ := pr.tip l sm
      obtain ⟨j,q,g,ne,u⟩ : ∃ j q g, j ≠ p ∧ P.Tip (U.erase i) j q g := by
        by_cases eq : a = p
        · subst a
          exact ih _ (erase_ssubset k.mem) pr h
        · exact ⟨a,b,f,eq,h⟩
      obtain ⟨ji,hj⟩ := mem_erase.mp u.mem
      refine ⟨j,q,g,ji,hj,mem_of_mem_erase u.parent,u.link,u.good,fun y hy a => ?_⟩
      by_cases yi : y = i
      · subst y
        exact (ne (k.only _ hj a.symm)).elim
      exact u.only _ (mem_erase.mpr ⟨yi,hy⟩) a
    · refine ⟨p,i,e,k.link.ne.symm,k.parent,k.mem,k.link.symm,k.good,fun y hy a => ?_⟩
      have sm : (U.erase p).card ≤ 1 := by rw [card_erase_of_mem k.parent]; omega
      exact card_le_one_iff.mp sm (mem_erase.mpr ⟨a.ne.symm,hy⟩)
        (mem_erase.mpr ⟨k.link.ne,k.mem⟩)

end TriangleFree.Forest.Model
