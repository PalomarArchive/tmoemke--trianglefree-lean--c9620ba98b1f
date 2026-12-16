-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Position
public import TriangleFree.Witness

@[expose] public section

/-!
The difference between the current bound and the original value
is a sum of nonnegative terms, one for each gate and each historical
row. Rows of zero charge need not be tight for equality.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {Y : Assignment n m}

def ones (Y : Assignment n m) (r : Row n m) : ℕ :=
  (r.filter fun t => readTest Y t = 1).card

theorem ones_eval (Y : Assignment n m) (r : Row n m) :
    (ones Y r : ℝ) = eval Y (rowScore r) := by
  rw [ones,← Finset.sum_boole,eval_row]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold readTest test
  rcases result_zero_or_one (result t (Y t.1)) with eq | eq <;> rw [eq] <;>
    simp only [zero_ne_one,↓reduceIte,ZMod.val_zero,ZMod.val_one,Nat.cast_one,Nat.cast_zero]

theorem ones_eq_one (Y : Assignment n m) (r : Row n m) :
    ones Y r = 1 ↔ ∃ t ∈ r, readTest Y t = 1 ∧ ∀ u ∈ r, u ≠ t → readTest Y u = 0 := by
  rw [ones,Finset.card_eq_one]
  constructor
  · rintro ⟨t,eq⟩
    have mem := Finset.mem_filter.mp (eq.symm ▸ Finset.mem_singleton_self t :
      t ∈ r.filter fun a => readTest Y a = 1)
    refine ⟨t,mem.1,mem.2,?_⟩
    intro u hu ne
    exact (result_zero_or_one (readTest Y u)).resolve_right fun h =>
      ne (Finset.mem_singleton.mp (eq ▸ Finset.mem_filter.mpr ⟨hu,h⟩))
  rintro ⟨t,ht,one,rest⟩
  refine ⟨t,?_⟩
  ext u
  by_cases eq : u = t
  · simp [eq,ht,one]
  rw [Finset.mem_filter,Finset.mem_singleton,iff_false_intro eq,iff_false]
  exact fun h => one_ne_zero (h.2.symm.trans (rest u h.1 eq))

def gateGap (Y : Assignment n m) (v : Fin n) : ℝ :=
  X.current v (X.A v) - priced K X.H X.payment.π X.payment.fee v (Y v)

def rowGap (Y : Assignment n m) (r : Row n m) : ℝ :=
  X.payment.fee r * ((ones Y r : ℝ) - 1)

theorem gate_nonneg (feas : Feasible W D Y) (v : Fin n) : 0 ≤ X.gateGap Y v :=
  sub_nonneg.mpr ((X.payment.certificate X.now.peak).localBound v _ (feas.1 v))

theorem row_nonneg (feas : Feasible W D Y) (r : Row n m) (hr : r ∈ X.H) :
    0 ≤ X.rowGap Y r := by
  rw [rowGap,ones_eval]
  exact mul_nonneg (X.payment.nonneg r hr) (sub_nonneg.mpr (row_valid (X.valid.2 r hr) feas.2))

theorem slack (feas : Feasible W D Y) :
    X.value - eval Y K = ∑ v, X.gateGap Y v + ∑ r ∈ X.H, X.rowGap Y r := by
  have eq := expect_priced (local_point feas) K X.H X.payment.anti X.payment.fee
  simp only [expect_point feas.1] at eq
  have gates : ∑ v, X.gateGap Y v = eval X.A X.current -
      eval Y (priced K X.H X.payment.π X.payment.fee) := by
    simp only [gateGap,eval,Finset.sum_sub_distrib]
  rw [gates,eq,value]
  simp only [rowGap,ones_eval,mul_sub,mul_one,Finset.sum_sub_distrib]
  abel

theorem gate_zero (feas : Feasible W D Y) (v : Fin n) :
    X.gateGap Y v = 0 ↔
      MaxWord (D v) (priced K X.H X.payment.π X.payment.fee v) (Y v) := by
  rw [gateGap,sub_eq_zero]
  constructor
  · intro eq
    refine ⟨feas.1 v,fun Z hZ => ?_⟩
    rw [← eq]
    exact (X.payment.certificate X.now.peak).localBound v Z hZ
  intro best
  obtain ⟨Z,hZ,_,e⟩ := X.lift
  exact le_antisymm ((e v).symm.trans_le (best.2 _ (hZ v).1))
    (sub_nonneg.mp (X.gate_nonneg feas v))

theorem row_zero (r : Row n m) (hr : r ∈ X.H) :
    X.rowGap Y r = 0 ↔ (0 < X.payment.fee r →
      ∃ t ∈ r, readTest Y t = 1 ∧ ∀ u ∈ r, u ≠ t → readTest Y u = 0) := by
  rw [rowGap,mul_eq_zero,sub_eq_zero,← ones_eq_one]
  constructor
  · intro h pos
    exact_mod_cast h.resolve_left pos.ne'
  intro f
  rcases (X.payment.nonneg r hr).eq_or_lt with h | h
  · exact Or.inl h.symm
  exact Or.inr (by exact_mod_cast f h)

theorem slack_iff (feas : Feasible W D Y) :
    X.value = eval Y K ↔
      (∀ v, MaxWord (D v) (priced K X.H X.payment.π X.payment.fee v) (Y v)) ∧
      ∀ r ∈ X.H, 0 < X.payment.fee r → ∃ t ∈ r, readTest Y t = 1 ∧
        ∀ u ∈ r, u ≠ t → readTest Y u = 0 := by
  have gates := fun v (_ : v ∈ Finset.univ) => X.gate_nonneg feas v
  have rows := X.row_nonneg feas
  rw [← sub_eq_zero,X.slack feas,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg gates) (Finset.sum_nonneg rows),
    Finset.sum_eq_zero_iff_of_nonneg gates,Finset.sum_eq_zero_iff_of_nonneg rows]
  simp only [Finset.mem_univ,forall_const,X.gate_zero feas]
  exact and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun hr => X.row_zero r hr)

theorem exact_of_value (feas : Feasible W D Y) (eq : X.value = eval Y K) :
    Dual.Exact W D K X.H Y :=
  ⟨X.valid,feas,fun _ law => (X.bound law).trans_eq eq⟩

end
end TriangleFree.Search.Position
