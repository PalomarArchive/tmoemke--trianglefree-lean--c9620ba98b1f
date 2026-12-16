-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LivePhasePath

@[expose] public section

/-!
Between two phases all disagreements are ordinary. An augmentation
can use a free port, so the guaranteed saving is one wire. Count its
two distinct occurrences and keep every other label fixed.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {p : Port n m}

def defects (X : Position W D K) := Finset.univ.filter fun p : Port n m =>
  X.A p.1 p.2 ≠ X.A (X.L.wire p).1 (X.L.wire p).2

def Aligned (X : Position W D K) := ∀ z, X.bits z = X.bits (X.L.mate z)

def Between (X : Position W D K) :=
  X.Positive ∧ X.Witnessed ∧ ∀ p : Port n m, X.L.marked p → X.A p.1 p.2 = X.c p

@[simp] theorem mem_defects : p ∈ X.defects ↔
    X.A p.1 p.2 ≠ X.A (X.L.wire p).1 (X.L.wire p).2 := by simp [defects]

theorem Between.done (h : X.Between) (none : X.defects = ∅) : X.Aligned := by
  rintro (p | p) <;> by_cases hp : X.L.marked p
  · rw [X.real_mate hp]; exact h.2.2 p hp
  · rw [Layout.mate,ite_eq_right hp]
    exact not_ne_iff.mp fun diff => (Finset.notMem_empty p)
      (none ▸ (mem_defects (X := X) (p := p)).mpr diff)
  · rw [X.copy_mate hp]; exact (h.2.2 p hp).symm
  rw [Layout.mate,ite_eq_right hp]

theorem Between.start (h : X.Between) (hp : p ∈ X.defects) :
    ∃ fault, X.Eligible (.inl p) fault := by
  have ne := mem_defects.mp hp
  have off : ¬X.L.marked p := fun m => ne (by rw [X.L.marked_fixed m])
  have bad : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p)) := by
    rw [Layout.mate,ite_eq_right off]
    exact ne
  exact ⟨bad,⟨h.2.1,fun q hq diff => (diff (h.2.2 q hq)).elim,
    fun g hg q hq z => ((h.1 q ⟨g,hg,hq⟩).ne' z).elim⟩,.inl h.1⟩

theorem Resolved.subset (res : X.Resolved a bad Y) (ready : X.Ready a bad) :
    Y.defects ⊆ X.defects := by
  intro q hq
  have target := res.sub q (mem_defects.mp hq)
  have f : X.bits (.inl q) ≠ X.bits (X.L.mate (.inl q)) := target.1
  rw [ready.plain target] at f
  exact mem_defects.mpr f

theorem Resolved.saves (hp : p ∈ X.defects)
    {fault : X.bits (.inl p) ≠ X.bits (X.L.mate (.inl p))}
    (res : X.Resolved (.inl p) fault Y) (ready : X.Ready (.inl p) fault) :
    Y.defects.card + 2 ≤ X.defects.card := by
  have ne := mem_defects.mp hp
  have rev : X.L.wire p ≠ p := fun e => ne (by rw [e])
  have off : ¬ X.L.marked p := fun m => rev (X.L.marked_fixed m)
  have wire : X.L.mate (.inl p) = .inl (X.L.wire p) := by
    rw [Layout.mate,ite_eq_right off]
  have first : p ∉ Y.defects := fun h =>
    (res.sub p (mem_defects.mp h)).2 (.inl rfl)
  have last : X.L.wire p ∉ Y.defects := fun h =>
    (res.sub _ (mem_defects.mp h)).2 (.inr wire.symm)
  have hrev : X.L.wire p ∈ X.defects := mem_defects.mpr (by rw [X.L.inv]; exact Ne.symm ne)
  have sub := Finset.insert_subset hrev (Finset.insert_subset hp (res.subset ready))
  have le := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [rev,last]),Finset.card_insert_of_notMem first] at le
  exact le

end TriangleFree.Search.Position
