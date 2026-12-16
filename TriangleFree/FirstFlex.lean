-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FirstPrice
public import TriangleFree.TurnsFlex
public import TriangleFree.Link

@[expose] public section

/-!
A zero visit can be reversed at every maximizer when the common
charge is positive. Exchange is used before adding the charge. The
reference, with the appropriate orientation, reads zero at every
charged test, even when several visits occur at one gate.
-/
namespace TriangleFree.Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    {m d : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}
    {X Y : Word m} {i j k : Fin m}
    {P : Fin d → Finset (Fin m)} {b : Word d} {a : Prices 𝕂 d} {p t : Fin d}

/-- At a zero reference, the total fee cannot decrease on exchanging
two coordinates, regardless of which one occurs in the test. -/
theorem feeGain_nonneg_of_zero (hne : i ≠ k) (ha : 0 ≤ a t)
    (hy : 0 < a t → siteBit P b Y t = 0) (X : Word m) :
    0 ≤ feeGain P b a X Y i k t := by
  have ref : a t = 0 ∨ siteBit P b Y t = 0 :=
    ha.eq_or_lt.imp Eq.symm hy
  by_cases hi : i ∈ P t
  · exact feeGain_reference hne hi ha ref X
  by_cases hk : k ∈ P t
  · have h := feeGain_reference hne.symm hk ha ref X
    have swap (Z : Word m) : flip Z k i = flip Z i k := by
      funext l
      simp [flip, or_comm]
    simpa only [feeGain, swap] using h
  rw [feeGain_zero _ _ _ _ hne (iff_of_false hi hk)]

/-- The selected site consists of two children. Every other charged
test contains both or neither. No restriction is needed on fees beyond
nonnegativity and a positive charge on the selected site. -/
theorem zero_reference_flexibility (h : Exchange S F) (hp : P p = {i,j})
    (together : ∀ t, 0 < a t → (i ∈ P t ↔ j ∈ P t))
    (ha : ∀ t, 0 ≤ a t) (pos : 0 < a p)
    (hy : MaxWord S (withFees F P b a) Y) (turn : Turn S (withFees F P b a) Y i j)
    (ref : ∀ t, 0 < a t → siteBit P b Y t = 0)
    (hx : MaxWord S (withFees F P b a) X) (hz : siteBit P b X p = 0) :
    Turn S (withFees F P b a) X i j := by
  have opposite : ∃ Z, MaxWord S (withFees F P b a) Z ∧ X i ≠ Z i ∧
      ∀ t, 0 < a t → siteBit P b Z t = 0 := by
    by_cases eq : X i = Y i
    · refine ⟨_,turn.2,by simp [flip,eq],fun t ht => ?_⟩
      rw [siteBit_keep _ _ turn.1 (together t ht), ref t ht]
    exact ⟨_,hy,eq,ref⟩
  obtain ⟨Z,hZ,ne,zero⟩ := opposite
  obtain ⟨k,hne,_,hle,ht⟩ := fee_exchange h hx hZ ne
  have hn (t) : 0 ≤ feeGain P b a X Z i k t :=
    feeGain_nonneg_of_zero hne (ha t) (zero t) X
  have eq : k = j := by
    by_contra hk
    have out : k ∉ P p := by simp [hp, hne.symm, hk]
    have gain : 0 < ∑ t, feeGain P b a X Z i k t := by
      refine Finset.sum_pos' (fun t _ => hn t) ⟨p, Finset.mem_univ _, ?_⟩
      rw [feeGain_both_zero hne (by simp [hp]) out hz (zero p pos)]
      exact mul_pos (by norm_num) pos
    exact gain.not_ge hle
  subst k
  exact (ht (Finset.sum_nonneg fun t _ => hn t)).1

end TriangleFree.Dual

namespace TriangleFree.CycleOdd.Trace
open TriangleFree.Dual TriangleFree.Search

variable {n m k : ℕ} {W : Wires n m} (C : Trace W.rev k) (A : Assignment n m)
    (same : C.AtGates) (S : Domain n m) (G : Table n m ℝ)
    (π : Port n m → ℝ) (fee : ℝ)

include same in
/-- The two arguments of a visit occur together in every test
charged at their gate. Tests at other gates may reuse the indices. -/
theorem first_together (i t : Fin k) (eq : (C.left i).1 = (C.left t).1) :
    (C.left i).2 ∈ (C.newMark A t).2.1 ↔ (C.right i).2 ∈ (C.newMark A t).2.1 := by
  by_cases e : i = t
  · subst t
    simp [newMark, joinTest, primitive]
  have ll : (C.left i).2 ≠ (C.left t).2 := fun h => e (C.left_inj (Prod.ext eq h))
  have lr : (C.left i).2 ≠ (C.right t).2 :=
    fun h => C.separate i t (Prod.ext (eq.trans (same t)) h)
  have rl : (C.right i).2 ≠ (C.left t).2 :=
    fun h => C.separate t i (Prod.ext (eq.symm.trans (same i)) h.symm)
  have rr : (C.right i).2 ≠ (C.right t).2 :=
    fun h => e (C.right_inj (Prod.ext ((same i).symm.trans (eq.trans (same t))) h))
  simp [newMark, joinTest, primitive, ll, lr, rl, rr]

local notation "H" => (fun (v : Fin n) (X : Word m) => G v X + fee * rowScore (C.markSet A) v X)

/-- At any zero mark of any maximizer of the charged table, both
orientations attain the gate maximum. -/
theorem first_flex (pos : 0 < fee) (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (H v) (A v))
    (ht : ∀ i, Link S H A (C.left i) (C.right i))
    (Y : Assignment n m) (hy : ∀ v, MaxWord (S v) (H v) (Y v))
    (i : Fin k) (hz : C.firstProject A same Y (C.left i).1 (C.left i).2 = false) :
    Link S H Y (C.left i) (C.right i) := by
  let v := (C.left i).1
  let P (t : Fin k) := (C.newMark A t).2.1
  let b (t : Fin k) := (C.newMark A t).2.2
  let a (t : Fin k) := if v = (C.left t).1 then fee else 0
  have eq : H v = withFees (G v) P b a := by
    funext X
    simp only [withFees, C.first_score A same, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    change _ = (if v = (C.left t).1 then fee else 0) * test (C.newMark A t) X
    split <;> simp
  have atGate (t) (ht : 0 < a t) : v = (C.left t).1 := by
    by_contra hn
    simp [a,hn] at ht
  have together (t) (ht : 0 < a t) : (C.left i).2 ∈ P t ↔ (C.right i).2 ∈ P t :=
    C.first_together A same i t (atGate t ht)
  have ref (t) (ht : 0 < a t) : siteBit P b (A v) t = 0 := by
    rw [atGate t ht]
    exact C.mark_zero A same t
  have hz' : siteBit P b (Y v) i = 0 := by
    change readTest Y (C.newMark A i) = 0
    rw [C.first_read_project A same, hz]
    rfl
  have hy' := hy v
  have ha' := ha v
  have ht' := (ht i).2
  refine ⟨same i, ?_⟩
  rw [eq] at ha' hy' ht' ⊢
  exact zero_reference_flexibility (h v) (by simp [P,newMark,joinTest,primitive])
    together (fun t => by unfold a; split; exact pos.le; exact le_rfl)
    (by simpa [a,v] using pos) ha' ht' ref hy' hz'


local notation "J" => (priced G {C.markSet A} π (fun _ => fee))

/-- Arbitrary linear port prices can be incorporated before charging
the parity row. Only the original table needs exchange. -/
theorem first_flex_priced (pos : 0 < fee) (h : ∀ v, Exchange (S v) (G v))
    (ha : ∀ v, MaxWord (S v) (J v) (A v))
    (ht : ∀ i, Link S J A (C.left i) (C.right i))
    (Y : Assignment n m) (hy : ∀ v, MaxWord (S v) (J v) (Y v))
    (i : Fin k) (hz : C.firstProject A same Y (C.left i).1 (C.left i).2 = false) :
    Link S J Y (C.left i) (C.right i) := by
  let G' : Table n m ℝ := fun v X => G v X + priceScore π v X
  have he (v) : Exchange (S v) (G' v) := exchange_adjust (h v) (fun j => π (v,j))
  have eq : J = fun v X => G' v X + fee * rowScore (C.markSet A) v X := by
    funext v X
    simp [priced,G']
  rw [eq] at ha ht hy ⊢
  exact C.first_flex A same S G' fee pos he ha ht Y hy i hz

end TriangleFree.CycleOdd.Trace
