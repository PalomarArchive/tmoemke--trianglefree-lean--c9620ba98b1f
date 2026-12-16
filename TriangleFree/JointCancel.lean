-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointThrough

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

theorem joint_site (h : H.Links e i u)
    {t : Fin n} (ht : t = i ∨ t = u)
    (sites : ({(H.edge e).1,(H.edge e).2} : Finset (Fin n)) ⊆ U) :
    t ∈ G.centers M (reported x) U V := by
  apply mem_union_left _ (mem_union_left _ (sites ?_))
  rcases h with h|h <;> simp only [h,mem_insert,mem_singleton] <;> first | exact ht | exact ht.symm

theorem forward_hub (F : Frame K w u v j e f)
    (same : ∀ t, H.edge t = G.edge (ι t)) (ok : G.Admissible M z)
    (left : G.Completed M {(H.edge e).1,(H.edge e).2} ∅ x z)
    (right : G.Completed M {(H.edge f).1,(H.edge f).2} ∅ y z) :
    forwardTerm H ι R x i e j = -forwardTerm H ι R y i f j := by
  have seeV : v ∈ G.centers M (reported x) {(H.edge e).1,(H.edge e).2} ∅ :=
    joint_site F.F (.inr rfl) Subset.rfl
  have seeU : u ∈ G.centers M (reported y) {(H.edge f).1,(H.edge f).2} ∅ :=
    joint_site F.H (.inr rfl) Subset.rfl
  have seeL : w ∈ G.centers M (reported x) {(H.edge e).1,(H.edge e).2} ∅ :=
    joint_site F.F (.inl rfl) Subset.rfl
  have seeR : w ∈ G.centers M (reported y) {(H.edge f).1,(H.edge f).2} ∅ :=
    joint_site F.H (.inl rfl) Subset.rfl
  have neg : R.signs x v false (Fin.castAdd 2 (ι j)) =
      -R.signs y u false (Fin.castAdd 2 (ι j)) := by
    rcases F.E with h|h
    · have eq := R.signs_edge (i := ι j) ok right left (by rw [← same,h]; exact seeU)
        (by rw [← same,h]; exact seeV) false
      rw [← same,h] at eq
      rw [eq,neg_neg]
    have eq := R.signs_edge (i := ι j) ok left right (by rw [← same,h]; exact seeV)
      (by rw [← same,h]; exact seeU) false
    rw [← same,h] at eq
    exact eq
  have off : ¬((H.edge j).1 = w ∨ (H.edge j).2 = w) := by
    have hu := F.H.ne.symm
    have hv := F.F.ne.symm
    rcases F.E with h|h <;> simp [h,hu,hv]
  by_cases mid : w = i
  · subst i
    simp only [forwardTerm,countAt_link F.F,countAt_link F.H,across_link F.F,across_link F.H,
      F.F.ne.symm,F.H.ne.symm,↓reduceIte,add_zero,Nat.cast_one,one_mul,neg,Int.cast_neg]
  have zero {t p : Fin n} {a : Fin m} {s : Transcript n k}
      (link : H.Links a w t) (miss : w ≠ p) (hz : R.signs s w false (Fin.castAdd 2 (ι j)) = 0) :
      forwardTerm H ι R s p a j = 0 := by
    by_cases hit : t = p
    · subst p
      rw [forwardTerm,across_link link.symm,hz,Int.cast_zero,mul_zero]
    simp [forwardTerm,countAt_link link,hit,miss]
  rw [zero F.F mid (joint_zero same left ok seeL fun h => off h.1),
    zero F.H mid (joint_zero same right ok seeR fun h => off h.1),neg_zero]

theorem through_reverse (l : P.Laws) (same : ∀ t, H.edge t = G.edge (ι t))
    (ok : G.Admissible M z) (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T)
    (left : G.Completed M {(H.edge e).1,(H.edge e).2} ∅ x z)
    (right : G.Completed M {(H.edge f).1,(H.edge f).2} ∅ y z) :
    P.through T ι R x i e f = -P.through T ι R y i f e := by
  unfold through
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun K hk => ?_
  have rev : jointPair H K f e ↔ jointPair H K e f :=
    ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  rw [if_congr rev rfl rfl]
  split
  · rename_i h
    obtain ⟨ch,on⟩ := P.chordOf_spec l hk
    have eq : P.chordOf T K = j := by simpa [Graph.single] using on
    rw [eq] at ch
    have out := ch.not_tree l
    obtain ⟨w,u,v,p,q,F,_,_⟩ := ch
    obtain ⟨a,b,ne⟩ := h
    simp only [F.eq,mem_insert,mem_singleton] at a b
    rcases a.resolve_left (fun h => out (h ▸ he)) with rfl|rfl <;>
      rcases b.resolve_left (fun h => out (h ▸ hf)) with rfl|rfl
    · exact (ne rfl).elim
    · exact forward_hub F same ok left right
    · exact forward_hub F.flip same ok left right
    exact (ne rfl).elim
  rw [neg_zero]

end TriangleFree.Forest.Model
