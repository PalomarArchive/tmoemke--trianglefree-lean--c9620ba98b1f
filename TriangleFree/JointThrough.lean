-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointCount

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

def across (H : Graph n m) (e : Fin m) (i : Fin n) : Fin n :=
  if i = (H.edge e).1 then (H.edge e).2 else (H.edge e).1

theorem across_link (link : H.Links e i u) : across H e i = u := by
  have ne := link.ne
  rcases link with h|h <;> simp [across,h,ne]

/-- At e's terminal i this is the contribution of the opposite end
of the chord j, sent on to its other book. -/
noncomputable def forwardTerm (H : Graph n m) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (x : Transcript n k) (i : Fin n) (e j : Fin m) : ℚ :=
  (countAt H i e : ℚ) * R.signs x (across H e i) false (Fin.castAdd 2 (ι j))

def jointPair (H : Graph n m) (K : H.Page) (e f : Fin m) : Prop :=
  e ∈ K.val ∧ f ∈ K.val ∧ e ≠ f

noncomputable def through (P : Model H β) (T : Finset (Fin n)) (ι : Fin m → Fin k)
    (R : G.TurnRule M) (x : Transcript n k) (i : Fin n) (e f : Fin m) : ℚ :=
  ∑ j : Fin m, ∑ K ∈ P.chords T (Graph.single j),
    if jointPair H K e f then forwardTerm H ι R x i e j else 0

theorem joint_partner (l : P.Laws) (hk : K ∈ P.chords T (Graph.single j))
    (he : e ∈ P.treeEdges T) (h : e ∈ K.val) :
    ∃! f, f ∈ P.treeEdges T ∧ jointPair H K e f := by
  have ch := (P.chordOf_spec l hk).1
  have out := ch.not_tree l
  obtain ⟨_,_,_,f,g,F,hf,hg⟩ := ch
  have ne := F.F.apart F.H F.E.ne.symm
  have cases' (t) (ht : t ∈ P.treeEdges T) (hit : t ∈ K.val) : t = f ∨ t = g := by
    simp only [F.eq,mem_insert,mem_singleton] at hit
    exact hit.resolve_left fun eq => out (eq ▸ ht)
  rcases cases' e he h with rfl|rfl
  · exact ⟨g,⟨hg,h,by simp [F.eq],ne⟩,fun t ht =>
      (cases' t ht.1 ht.2.2.1).resolve_left ht.2.2.2.symm⟩
  exact ⟨f,⟨hf,h,by simp [F.eq],ne.symm⟩,fun t ht =>
    (cases' t ht.1 ht.2.2.1).resolve_right ht.2.2.2.symm⟩

theorem through_sum (l : P.Laws) (he : e ∈ P.treeEdges T) :
    (∑ f ∈ P.treeEdges T, P.through T ι R x i e f) =
    ∑ j : Fin m, ((P.routed T (Graph.single j) e).card : ℚ) * forwardTerm H ι R x i e j := by
  unfold through
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  have count : ((P.routed T (Graph.single j) e).card : ℚ) * forwardTerm H ι R x i e j =
      ∑ _ ∈ P.routed T (Graph.single j) e, forwardTerm H ι R x i e j := by
    rw [sum_const,nsmul_eq_mul]
  rw [count,routed,sum_filter]
  refine sum_congr rfl fun K hk => ?_
  by_cases h : e ∈ K.val
  · obtain ⟨f,⟨hf,pair⟩,uniq⟩ := joint_partner l hk he h
    rw [sum_eq_single_of_mem f hf,ite_eq_left pair,ite_eq_left h]
    exact fun g hg ne => ite_eq_right (fun p => ne (uniq g ⟨hg,p⟩))
  simp [jointPair,h]

theorem hubTerm_split (l : P.Laws) (he : e ∈ P.treeEdges T) :
    -(∑ j, (P.hubTerm T ι R x e i j : ℚ)) =
      P.starPart T ι R x i e - ∑ f ∈ P.treeEdges T, P.through T ι R x i e f := by
  rw [through_sum l he,starPart,← sum_sub_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i ∈ ({(H.edge e).1,(H.edge e).2} : Finset (Fin n))
  · have one : countAt H i e = 1 := by
      simp only [mem_insert,mem_singleton] at h
      exact ite_eq_left (h.imp Eq.symm Eq.symm)
    simp only [hubTerm,h,↓reduceIte,jointCount,forwardTerm,across,one,one_mul]
    push_cast
    ring
  have zero : countAt H i e = 0 := by
    simp only [mem_insert,mem_singleton] at h
    exact ite_eq_right (fun t => h (t.imp Eq.symm Eq.symm))
  simp [hubTerm_miss h,jointCount,forwardTerm,zero]

end TriangleFree.Forest.Model
