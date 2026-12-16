-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

theorem joint_unit (same : ∀ t, H.edge t = G.edge (ι t))
    (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (hv : i ∈ G.centers M (reported x) U V)
    (hit : (H.edge j).1 = i ∨ (H.edge j).2 = i)
    (ne : M (ι j) ≠ reported x (ι j)) :
    |R.signs x i false (Fin.castAdd 2 (ι j))| = 1 := by
  rw [same] at hit
  have act := (R.size c ok hv false (Fin.castAdd 2 (ι j))).1
    ((G.star_changed (c.coherence ok) c.legal (answer_mem (c.queried hv)) M _).mpr ⟨hit,ne⟩)
  rcases act with h|h <;> simp [h]

theorem joint_chord (l : P.Laws) (he : e ∈ P.treeEdges T)
    (link : H.Links e i u) (hk : K ∈ P.routed T (Graph.single j) e) :
    (((H.edge j).1 = i ∨ (H.edge j).2 = i) ∧ ¬((H.edge j).1 = u ∨ (H.edge j).2 = u)) ∨
    (((H.edge j).1 = u ∨ (H.edge j).2 = u) ∧ ¬((H.edge j).1 = i ∨ (H.edge j).2 = i)) := by
  obtain ⟨ch,h⟩ := mem_routed.mp hk
  obtain ⟨edge,on⟩ := P.chordOf_spec l ch
  have eq : P.chordOf T K = j := by simpa [Graph.single] using on
  rw [eq] at edge
  have out := edge.not_tree l
  obtain ⟨w,p,q,f,g,F,_,_⟩ := edge
  simp only [F.eq,mem_insert,mem_singleton] at h
  have pw := F.H.ne.symm
  have qw := F.F.ne.symm
  rcases h with rfl|rfl|rfl
  · exact (out he).elim
  · rcases link.cases_ends F.F with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases F.E with h|h <;> simp [h,pw,qw]
  rcases link.cases_ends F.H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases F.E with h|h <;> simp [h,pw,qw]

theorem hubTerm_abs (l : P.Laws) (same : ∀ t, H.edge t = G.edge (ι t))
    (c : G.Completed M U V x z) (ok : G.Admissible M z)
    (he : e ∈ P.treeEdges T) (link : H.Links e i u)
    (hi : i ∈ G.centers M (reported x) U V) (hu : u ∈ G.centers M (reported x) U V)
    (ne : M (ι j) ≠ reported x (ι j)) :
    |P.hubTerm T ι R x e i j| = ((P.fan T (Graph.single j) e i).card : ℤ) +
      (Graph.single j e).toNat + (P.routed T (Graph.single j) e).card := by
  rw [hubTerm_link link]
  by_cases ch : (P.routed T (Graph.single j) e).Nonempty
  · obtain ⟨K,hk⟩ := ch
    obtain ⟨edge,on⟩ := P.chordOf_spec l (mem_routed.mp hk).1
    have eq : P.chordOf T K = j := by simpa [Graph.single] using on
    have no : P.fan T (Graph.single j) e i = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun L hl => ?_
      apply P.chord_ne_spoke l (mem_routed.mp hk).1 hl
      rw [eq]
      exact Eq.symm (by simpa [Graph.single] using (P.spoke_removed he hl).2.1)
    have no' : e ≠ j := by rintro rfl; exact edge.not_tree l (eq.symm ▸ he)
    have zero : Graph.single j e = false := by simp [Graph.single,no']
    rw [zero,no]
    rcases joint_chord l he link hk with ⟨hit,off⟩|⟨hit,off⟩
    · simp [joint_zero (j := j) (R := R) same c ok hu (fun h => off h.1),
        abs_mul,joint_unit (R := R) same c ok hi hit ne]
    simp [joint_zero (j := j) (R := R) same c ok hi (fun h => off h.1),
      abs_mul,joint_unit (R := R) same c ok hu hit ne]
  rw [not_nonempty_iff_eq_empty.mp ch,card_empty,Nat.cast_zero,zero_mul,sub_zero,
    add_zero,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤
      ((P.fan T (Graph.single j) e i).card : ℤ) + (Graph.single j e).toNat)]
  by_cases hit : (H.edge j).1 = i ∨ (H.edge j).2 = i
  · rw [joint_unit (R := R) same c ok hi hit ne,mul_one]
  have no : P.fan T (Graph.single j) e i = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun L hl => hit ?_
    obtain ⟨_,_,_,_,_,_,F,on⟩ := mem_fan.mp hl
    simp only [Graph.single,decide_eq_true_eq] at on
    subst j
    rcases F.H with h|h <;> simp [h]
  have no' : e ≠ j := by rintro rfl; apply hit; rcases link with h|h <;> simp [h]
  simp [no,Graph.single,no']

end TriangleFree.Forest.Model
