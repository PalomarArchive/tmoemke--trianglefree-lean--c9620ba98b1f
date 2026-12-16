-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Recipe

@[expose] public section

/-!
Installing one row on an arbitrary live frontier. The support of a
child distinguishes its new test from all other new tests. The sites
may be merged in any order, with all untouched arguments preserved.
-/
namespace TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {H : Family n m} {A V : Row n m}
    {L R : Fin k → Test n m} {x y : Fin k → ZMod 2} {next : Equiv.Perm (Fin k)}
    {real : Fin k → Prop} {out : Fin k → Row n m}

/-- Nonempty supports are preserved for use in the next round. -/
theorem Edit.nonempty_support (e : Edit A V) (size : ∀ t ∈ A, t.2.1.Nonempty) :
    ∀ t ∈ V, t.2.1.Nonempty := by
  induction e with
  | keep => exact size
  | drop _ sub ih => exact fun _ ht => ih _ (sub ht)
  | merge _ ha _ _ _ _ ih =>
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | rest
    · subst t
      obtain ⟨i,hi⟩ := ih _ ha
      exact ⟨i,Finset.mem_union.mpr (.inl hi)⟩
    exact ih _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase rest))

/-- A nonempty frontier argument identifies the unique frontier
argument at its gate containing its support. -/
theorem Frontier.identify (f : Frontier H A) {a b : Test n m}
    (ha : a ∈ A) (hb : b ∈ A) (size : a.2.1.Nonempty)
    (same : a.1 = b.1) (sub : a.2.1 ⊆ b.2.1) : a = b := by
  by_contra ne
  obtain ⟨j,hj⟩ := size
  exact Finset.disjoint_left.mp (f.separate _ ha _ hb ne same) hj (sub hj)

namespace Recipe

variable (h : Recipe W H A L R x y next real out)

include h in
theorem fresh {i : Fin k} (hi : real i) :
    joinTest (L i) (R i) (x i + y i) ∉ A := by
  obtain ⟨hl,hr,ne,gate,_⟩ := h.site i hi
  intro old
  have f := h.history.valid.2
  have left := f.identify hl old (h.size _ hl) rfl Finset.subset_union_left
  have right := f.identify hr old (h.size _ hr) gate.symm Finset.subset_union_right
  exact ne (left.trans right.symm)

include h in
theorem fresh_ne {i j : Fin k} (hi : real i) (hj : real j) (ne : i ≠ j) :
    joinTest (L i) (R i) (x i + y i) ≠ joinTest (L j) (R j) (x j + y j) := by
  obtain ⟨a,_,_,_,_⟩ := h.site i hi
  obtain ⟨b,c,_,gate,_⟩ := h.site j hj
  obtain ⟨ab,ac,_⟩ := h.separate i j hi hj ne
  have f := h.history.valid.2
  have dis := apart_join gate (f.separate _ a _ b ab) (f.separate _ a _ c ac) (x j + y j)
  intro eq
  rw [← eq] at dis
  obtain ⟨z,hz⟩ := h.size _ a
  exact Finset.disjoint_left.mp (dis rfl) hz (Finset.mem_union.mpr (.inl hz))

include h in
theorem outputs : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint out := by
  have mixed (i j) (hi : real i) (hj : ¬ real j) : Disjoint (out i) (out j) := by
    rw [(h.site _ hi).2.2.2.2]
    exact Finset.disjoint_singleton_left.mpr fun m => h.fresh hi (h.live _ hj _ m).1
  intro i _ j _ ne
  change Disjoint (out i) (out j)
  by_cases hi : real i
  · by_cases hj : real j
    · rw [(h.site _ hi).2.2.2.2,(h.site _ hj).2.2.2.2]
      exact Finset.disjoint_singleton_left.mpr fun m =>
        h.fresh_ne hi hj ne (Finset.mem_singleton.mp m)
    exact mixed i j hi hj
  by_cases hj : real j
  · exact (mixed j i hj hi).symm
  exact h.apart i j hi hj ne

include h in
theorem visits (i : Fin k) : Visit H (L i) (R i) (x i + y i) (out i) := by
  by_cases hi : real i
  · obtain ⟨hl,hr,ne,gate,eq⟩ := h.site i hi
    rw [eq]
    exact .site _ gate (h.history.valid.2.separate _ hl _ hr ne gate)
  exact h.center _ hi

def circuit : Circuit W H k where
  left := L
  right := R
  refL := x
  refR := y
  next := next
  out := out
  visits := h.visits
  wires := h.wires
  unique := h.unique
  separate := h.outputs

include h in
theorem merge_sites (I : Finset (Fin k)) (valid : ∀ i ∈ I, real i) :
    ∃ V, Edit A V ∧
      (∀ t ∈ A, (∀ i ∈ I, t ≠ L i ∧ t ≠ R i) → t ∈ V) ∧
      ∀ i ∈ I, joinTest (L i) (R i) (x i + y i) ∈ V := by
  induction I using Finset.induction_on with
  | empty => exact ⟨A,.keep A,fun _ m _ => m,by simp⟩
  | @insert i I new ih =>
    have prev (j) (m : j ∈ I) := valid j (Finset.mem_insert_of_mem m)
    have hi := valid i (Finset.mem_insert_self _ _)
    obtain ⟨V,edit,keep,done⟩ := ih prev
    obtain ⟨a,b,ne,gate,_⟩ := h.site i hi
    have sep (j) (m : j ∈ I) := h.separate i j hi (prev j m) (fun e => new (e.symm ▸ m))
    have left := keep _ a (fun j m => ⟨(sep j m).1,(sep j m).2.1⟩)
    have right := keep _ b (fun j m =>
      ⟨(h.separate j i (prev j m) hi (fun e => new (e ▸ m))).2.1.symm,(sep j m).2.2⟩)
    refine ⟨_,edit.merge left right ne gate (x i + y i),?_,?_⟩
    · intro t ht off
      obtain ⟨hl,hr⟩ := off i (Finset.mem_insert_self _ _)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hr,Finset.mem_erase.mpr
        ⟨hl,keep t ht (fun j m => off j (Finset.mem_insert_of_mem m))⟩⟩)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | m
    · exact Finset.mem_insert_self _ _
    have old := h.fresh (prev j m)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => old (e.symm ▸ b),
      Finset.mem_erase.mpr ⟨fun e => old (e.symm ▸ a),done _ m⟩⟩)

include h in
/-- Each real merge combines two nonempty arguments. A previously
charged test meeting the first would be contained in it, so it
cannot also contain the second. -/
theorem new_row {i : Fin k} (hi : real i) : Finset.univ.biUnion out ∉ H := by
  obtain ⟨hl,hr,ne,gate,eq⟩ := h.site i hi
  let t := joinTest (L i) (R i) (x i + y i)
  have mem : t ∈ Finset.univ.biUnion out :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by rw [eq]; exact Finset.mem_singleton_self _⟩
  have f := h.history.valid.2
  intro old
  rcases f.old _ old _ mem _ hl rfl with inside | apart
  · obtain ⟨p,hp⟩ := h.size _ hr
    exact Finset.disjoint_left.mp (f.separate _ hl _ hr ne gate)
      (inside (Finset.mem_union.mpr (.inr hp))) hp
  obtain ⟨p,hp⟩ := h.size _ hl
  exact Finset.disjoint_left.mp apart (Finset.mem_union.mpr (.inl hp)) hp

include h in
theorem install_live :
    ∃ V, Edit A V ∧ (∀ t ∈ A, (∀ i, real i → t ≠ L i ∧ t ≠ R i) → t ∈ V) ∧
      Finset.univ.biUnion out ⊆ V ∧ History W (insert (Finset.univ.biUnion out) H) V := by
  classical
  let I := Finset.univ.filter real
  have active (i) : i ∈ I ↔ real i := by simp [I]
  obtain ⟨V,edit,keep,done⟩ := h.merge_sites I (fun i m => (active i).mp m)
  have old (t) (ht : t ∈ A) (off : ∀ i, real i → t ≠ L i ∧ t ≠ R i) : t ∈ V :=
    keep _ ht (fun i m => off i ((active i).mp m))
  have live : Finset.univ.biUnion out ⊆ V := by
    intro t ht
    obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp ht
    change t ∈ out i at m
    by_cases hi : real i
    · rw [(h.site i hi).2.2.2.2] at m
      rw [Finset.mem_singleton.mp m]
      exact done i ((active i).mpr hi)
    obtain ⟨a,b⟩ := h.live i hi t m
    exact old t a b
  exact ⟨V,edit,old,live,History.step h.history h.circuit edit live⟩

include h in
theorem install :
    ∃ V, Edit A V ∧ (∀ t ∈ A, (∀ i, real i → t ≠ L i ∧ t ≠ R i) → t ∈ V) ∧
      History W (insert (Finset.univ.biUnion out) H) V := by
  obtain ⟨V,edit,old,_,hist⟩ := h.install_live
  exact ⟨V,edit,old,hist⟩

end Recipe
end TriangleFree.Dual
