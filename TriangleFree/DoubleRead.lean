-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleMarginal
public import TriangleFree.DoubleStar

@[expose] public section

/-! A set of answers meeting every edge determines all edge bits.
Each unqueried vertex needs one separate extension of the transcript to
check its degree. These extensions need not be mutually consistent. -/
namespace TriangleFree.Graph
open Finset Query
open scoped Classical

variable {n m k : ℕ} (G : Graph n m) {s : Finset (Fin n × Star m)}

theorem StarSide.consensus {G : Graph n m} {side : Star m → Small m}
    (ok : G.StarSide s side) (coh : Coherent s) (i : Fin m)
    {u v : Fin n} {a b : Star m} (ha : (u,a) ∈ s) (hb : (v,b) ∈ s)
    (hu : (G.edge i).1 = u ∨ (G.edge i).2 = u)
    (hv : (G.edge i).1 = v ∨ (G.edge i).2 = v) :
    i ∈ (side a).val ↔ i ∈ (side b).val := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · rw [coh _ _ _ ha hb]
  · exact ok.agree i a b ha hb
  · exact (ok.agree i b a hb ha).symm
  · rw [coh _ _ _ ha hb]

/-- First-copy union of edge reports on a transcript. -/
noncomputable def reported (s : Finset (Fin n × Star m)) : Word m :=
  fun i => decide (∃ v a, (v,a) ∈ s ∧ i ∈ a.1.val)

theorem reported_iff (i : Fin m) :
    reported s i = true ↔ ∃ v a, (v,a) ∈ s ∧ i ∈ a.1.val := by
  simp only [reported, decide_eq_true_eq]

variable {test : Finset (Fin n × Star m) → Prop}
    (P : Law (Fin n) (Star m) k) (sound : Sound (G.starSpec test) P)
    (hs : s.card < k) (meet : ∀ i, ∃ u a, (u,a) ∈ s ∧
      ((G.edge i).1 = u ∨ (G.edge i).2 = u))
include sound hs meet

theorem reported_answer (v : Fin n) (a : Star m) (pos : 0 < P.mass (insert (v,a) s))
    (i : Fin m) (hi : (G.edge i).1 = v ∨ (G.edge i).2 = v) :
    reported s i = true ↔ i ∈ a.1.val := by
  have le : (insert (v,a) s).card ≤ k := (card_insert_le _ _).trans hs
  have coh := P.coherent_positive le pos
  have ok := (sound _ le pos).1.1
  constructor
  · intro h
    obtain ⟨u,b,hb,j⟩ := (reported_iff i).mp h
    have mem : (u,b) ∈ insert (v,a) s := mem_insert_of_mem hb
    exact (ok.consensus coh i mem (mem_insert_self ..) (ok.incident u b mem i j) hi).mp j
  · intro h
    obtain ⟨u,b,hb,j⟩ := meet i
    exact (reported_iff i).mpr ⟨u,b,hb,(ok.consensus coh i
      (mem_insert_self ..) (mem_insert_of_mem hb) hi j).mp h⟩

theorem reported_feasible (pos : 0 < P.mass s) : G.Feasible (reported s) := by
  constructor
  · intro v
    obtain ⟨a,pa⟩ := P.positive_answer hs pos v
    have ok := (sound _ ((card_insert_le _ _).trans hs) pa).1.1
    have edges : G.starEdges (reported s) v = a.1.val := by
      ext i
      rw [mem_starEdges]
      constructor
      · exact fun h => (G.reported_answer P sound hs meet v a pa i h.1).mp h.2
      · intro h
        have inc := ok.incident v a (mem_insert_self ..) i h
        exact ⟨inc, (G.reported_answer P sound hs meet v a pa i inc).mpr h⟩
    rw [← card_starEdges, edges]
    exact_mod_cast a.1.property
  · intro i j l ht hi hj
    have ok := (sound _ hs.le pos).1.1
    obtain ⟨u,a,ha,ia⟩ := (reported_iff i).mp hi
    obtain ⟨v,b,hb,jb⟩ := (reported_iff j).mp hj
    apply Bool.eq_false_iff.mpr
    intro hl
    obtain ⟨w,c,hc,lc⟩ := (reported_iff l).mp hl
    exact ok.avoid i j l ht u a v b w c ha hb hc ia jb lc

end TriangleFree.Graph
