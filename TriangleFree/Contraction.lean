-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Marks

@[expose] public section

/-! A contraction creates fresh parity tests at real sites. Its other
tests are inherited from absorbed centers. A center contributes every
test except its two cycle marks. -/
namespace TriangleFree.Dual
variable {n m k : ℕ} {W : Wires n m} {H : Family n m}

def joinTest (a b : Test n m) (d : ZMod 2) : Test n m :=
  (a.1, a.2.1 ∪ b.2.1, decide (bias a + bias b + d = 1))

theorem join_bias (a b : Test n m) (d : ZMod 2) :
    bias (joinTest a b d) = bias a + bias b + d := by
  have x := result_zero_or_one (bias a + bias b + d)
  change (if decide (bias a + bias b + d = 1) then (1 : ZMod 2) else 0) = _
  rcases x with eq | eq <;> simp [eq]

theorem join_read {a b : Test n m} (gate : a.1 = b.1)
    (dj : Disjoint a.2.1 b.2.1) (d : ZMod 2) (A : Assignment n m) :
    readTest A (joinTest a b d) = readTest A a + readTest A b + d := by
  unfold readTest result
  rw [join_bias]
  simp only [joinTest, parity, Finset.sum_union dj, gate]
  ring

/-- At a real site d is the sum modulo two of the reference bits.
At a center the selected cycle mark contributes a single unit. -/
inductive Visit (H : Family n m) (a b : Test n m) : ZMod 2 → Row n m → Prop
  | site (d : ZMod 2) (gate : a.1 = b.1) (dj : Disjoint a.2.1 b.2.1) :
      Visit H a b d {joinTest a b d}
  | center (r : Row n m) (old : r ∈ H) (ha : a ∈ r) (hb : b ∈ r) (ne : a ≠ b) :
      Visit H a b 1 ((r.erase a).erase b)

theorem visit_sum (hist : ValidRows W H) (A : Assignment n m) (agree : Agrees W A)
    {a b : Test n m} {d : ZMod 2} {out : Row n m} (visit : Visit H a b d out) :
    ∑ t ∈ out, readTest A t = readTest A a + readTest A b + d := by
  cases visit with
  | site d gate dj => rw [Finset.sum_singleton, join_read gate dj]
  | center r old ha hb ne =>
    have odd : ∑ t ∈ r, readTest A t = 1 := row_odd (hist.2 r old) agree
    have mem : b ∈ r.erase a := Finset.mem_erase.mpr ⟨ne.symm,hb⟩
    rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ mem] at odd
    exact (by decide : ∀ x y z : ZMod 2, x + z + y = 1 → x = y + z + 1) _ _ _ odd

/-- Cycle incidences are indexed by visits. A permutation matches
right ends to left ends. Connectedness is unnecessary for this identity. -/
structure Circuit (W : Wires n m) (H : Family n m) (k : ℕ) where
  left : Fin k → Test n m
  right : Fin k → Test n m
  refL : Fin k → ZMod 2
  refR : Fin k → ZMod 2
  next : Equiv.Perm (Fin k)
  out : Fin k → Row n m
  visits : ∀ i, Visit H (left i) (right i) (refL i + refR i) (out i)
  wires : ∀ A, Agrees W A → ∀ i, readTest A (right i) = readTest A (left (next i))
  unique : ∃ i, refR i ≠ refL (next i) ∧ ∀ j, j ≠ i → refR j = refL (next j)
  separate : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint out

namespace Circuit
variable (C : Circuit W H k)

def row : Row n m := Finset.univ.biUnion C.out

theorem ref_odd : ∑ i, (C.refL i + C.refR i) = 1 := by
  rw [Finset.sum_add_distrib, ← Equiv.sum_comp C.next C.refL, ← Finset.sum_add_distrib]
  obtain ⟨i, ne, unique⟩ := C.unique
  rw [Finset.sum_eq_single i]
  · exact (by decide : ∀ x y : ZMod 2, y ≠ x → x + y = 1) _ _ ne
  · intro j _ hj
    rw [unique j hj]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) _
  · simp

theorem odd (hist : ValidRows W H) : OddOn W C.row := by
  intro A agree
  rw [row, Finset.sum_biUnion C.separate]
  simp only [visit_sum hist A agree (C.visits _)]
  rw [Finset.sum_add_distrib, C.ref_odd, Finset.sum_add_distrib]
  have e : ∑ i, readTest A (C.right i) = ∑ i, readTest A (C.left i) := by
    simp only [C.wires A agree]
    exact Equiv.sum_comp C.next (fun i => readTest A (C.left i))
  rw [e]
  exact (by decide : ∀ x : ZMod 2, x + x + 1 = 1) _

end Circuit
end TriangleFree.Dual
