-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpRows
public import TriangleFree.DigitsReply

@[expose] public section

namespace TriangleFree

variable {m p r s b k : ℕ}

theorem SmallEntry.ratBits_le {v : ℚ} (h : SmallEntry k v) : ratBits v ≤ 3 + k.log2 := by
  obtain ⟨z,rfl,hz⟩ := h
  have he : z.natAbs ≤ k := Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hz)
  have hm : z.natAbs.log2 ≤ k.log2 := by
    by_cases h : z.natAbs = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (he.trans_lt Nat.lt_log2_self))
  simp only [ratBits,Rat.num_intCast,Rat.den_intCast,show (1 : ℕ).log2 = 0 by decide]
  omega

namespace Lp

/-- Rational payload of the dense LP, with the same per-rational
convention as the input weight vector. Dimensions are specified separately. -/
def bitCost (A : Lp p r) : ℕ :=
  (∑ i, weightBits (A.row i)) + weightBits A.rhs + weightBits A.obj

def entryCount (p r : ℕ) := r*p+r+p

def VecBits (w : Vec p) (b : ℕ) : Prop := ∀ i, ratBits (w i) ≤ b

def RowBits (R : Rows p r) (b : ℕ) : Prop :=
  ∀ i, VecBits (R i).1 b ∧ ratBits (R i).2 ≤ b

def BitBound (A : Lp p r) (b : ℕ) : Prop :=
  (∀ i, VecBits (A.row i) b ∧ ratBits (A.rhs i) ≤ b) ∧ VecBits A.obj b

theorem BitBound.ofRows {R : Rows p r} {w : Vec p} (h : RowBits R b) (hw : VecBits w b) :
    (ofRows R w).BitBound b := ⟨h,hw⟩

theorem VecBits.cost {w : Vec p} (h : VecBits w b) : weightBits w ≤ p*b := by
  rw [weightBits_eq_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

theorem BitBound.cost {A : Lp p r} (h : A.BitBound b) :
    A.bitCost ≤ entryCount p r * b := by
  have rows : (∑ i, weightBits (A.row i)) ≤ r * (p*b) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (h.1 i).1.cost
  have rhs : VecBits A.rhs b := fun i => (h.1 i).2
  rw [bitCost,entryCount,add_mul,add_mul,mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add rows rhs.cost) h.2.cost

theorem zero_bits (hb : 3 ≤ b) : ratBits 0 ≤ b :=
  (SmallEntry.zero 0).ratBits_le.trans (by simpa [Nat.log2_def] using hb)

theorem one_bits (hb : 3 ≤ b) : ratBits 1 ≤ b :=
  (SmallEntry.one (by decide : 0 < 1)).ratBits_le.trans (by simpa [Nat.log2_def] using hb)

theorem neg_bits (v : ℚ) : ratBits (-v) = ratBits v := by
  simp [ratBits]

theorem VecBits.zero (p : ℕ) (hb : 3 ≤ b) : VecBits (0 : Vec p) b := fun _ => zero_bits hb

theorem VecBits.neg {w : Vec p} (h : VecBits w b) : VecBits (-w) b := by
  intro i
  rw [Pi.neg_apply,neg_bits]
  exact h i

theorem VecBits.append {w : Vec p} {v : Vec m} (h : VecBits w b) (g : VecBits v b) :
    VecBits (Fin.append w v) b :=
  (forall_append (fun q => ratBits q ≤ b) w v).mpr ⟨h,g⟩

theorem RowBits.append {A : Rows p r} {B : Rows p s} (h : RowBits A b) (g : RowBits B b) :
    RowBits (Fin.append A B) b :=
  (forall_append (fun q : Vec p × ℚ => VecBits q.1 b ∧ ratBits q.2 ≤ b) A B).mpr ⟨h,g⟩

theorem RowBits.equality {w : Vec p} {v : ℚ} (h : VecBits w b) (g : ratBits v ≤ b) :
    RowBits (equality w v) b := by
  apply RowBits.append
  · exact fun _ => ⟨h,g⟩
  exact fun _ => ⟨h.neg,(neg_bits v).le.trans g⟩

theorem RowBits.zeros {a : Fin r → Vec p} (h : ∀ i, VecBits (a i) b) (hb : 3 ≤ b) :
    RowBits (zeros a) b := by
  unfold Lp.zeros
  refine (forall_cast (fun q : Vec p × ℚ => VecBits q.1 b ∧ ratBits q.2 ≤ b) _ _).mpr ?_
  exact RowBits.append (A := fun i => (a i,0)) (B := fun i => (-a i,0))
    (fun i => ⟨h i,zero_bits hb⟩) (fun i => ⟨(h i).neg,zero_bits hb⟩)

end Lp

end TriangleFree
