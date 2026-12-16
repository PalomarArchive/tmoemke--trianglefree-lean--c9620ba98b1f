-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRoot
public import TriangleFree.LiveAlternate
public import TriangleFree.Advance

@[expose] public section

/-!
Test two maximizing assignments that keep the ordinary faults and
their bits fixed. On targets use weight minus one at *both* ends.
This test is not a price direction. It allows arbitrary hits, since
a target contributes zero to the difference of the two assignments.
-/
namespace TriangleFree.Search
open TriangleFree.Dual
open scoped Classical

namespace Network
variable {P : Type*} (N : Network P) {p q : P}

noncomputable def testWeight (p : P) : ℝ :=
  if N.ok p then N.slope ℝ p else if N.Input p then 1 else -1

variable {N}

theorem test_input (h : N.Input p) : N.testWeight p = 1 := by
  simp [testWeight,h,slope_input h]

theorem test_lower (N : Network P) (p : P) : -1 ≤ N.testWeight p := by
  unfold testWeight slope
  split_ifs <;> norm_num

theorem test_pair (clear : ¬ N.Collision) (h : N.ok p) :
    N.testWeight (N.mate p) = -N.testWeight p := by
  simp only [testWeight,ite_eq_left h,ite_eq_left ((N.paired _).mpr h),slope_pair clear h]

theorem test_turn (clear : ¬ N.Collision) (e : N.edge p q) :
    N.testWeight p + N.testWeight q ≤ 0 := by
  have neg {a b} (ha : N.Input a) (edge : N.edge a b) : N.testWeight b = -1 := by
    have no : ¬ N.Input b := fun h => clear ⟨_,_,ha,h,edge⟩
    by_cases h : N.ok b
    · simp [testWeight,h,slope,no,show N.Input (N.mate b) from .step ha edge h]
    simp [testWeight,h,no]
  have low {a} (h : ¬ N.Input a) : N.testWeight a ≤ 0 := by
    unfold testWeight
    split
    · exact slope_nonpos h
    simp
  by_cases hp : N.Input p
  · rw [test_input hp,neg hp e]
    norm_num
  by_cases hq : N.Input q
  · rw [test_input hq,neg hq (N.sym e)]
    norm_num
  exact add_nonpos (low hp) (low hq)

end Network

namespace Position
variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {U : Assignment n m}
    {a : Port n m ⊕ Port n m} {bad : X.bits a ≠ X.bits (X.L.mate a)}

/-- Both words agree on the wire, or both bits are unchanged. -/
def SameOrdinary (U : Assignment n m) : Prop :=
  ∀ p : Port n m,
    (X.A p.1 p.2 = X.A (X.L.wire p).1 (X.L.wire p).2 ∧
     U p.1 p.2 = U (X.L.wire p).1 (X.L.wire p).2) ∨
    (U p.1 p.2 = X.A p.1 p.2 ∧
     U (X.L.wire p).1 (X.L.wire p).2 = X.A (X.L.wire p).1 (X.L.wire p).2)

noncomputable def testChange (N : Network (Port n m ⊕ Port n m))
    (U : Assignment n m) (p : Port n m) : ℝ :=
  if X.A p.1 p.2 ≠ U p.1 p.2 then N.testWeight (.inl p) else 0

local notation "N" => X.net a bad

theorem test_bound (clear : ¬ (N).Collision)
    (peak : ∀ v, MaxWord (X.S v) (X.current v) (U v)) (fixed : X.SameOrdinary U) :
    (∑ j ∈ X.L.groups, ∑ p ∈ j, X.testChange (N) U p) ≤ 0 := by
  have pair (p : Port n m) (h : ¬X.L.marked p) :
      X.testChange (N) U p + X.testChange (N) U (X.L.wire p) = 0 := by
    rcases fixed p with ⟨old,new⟩ | ⟨eq,eq'⟩
    · have wire : (N).mate (.inl p) = .inl (X.L.wire p) := ite_eq_right h
      have ok : (N).ok (.inl p) := by
        change X.bits (.inl p) = X.bits ((N).mate (.inl p))
        rw [wire]
        exact old
      have rate := Network.test_pair clear ok
      rw [wire] at rate
      simp only [testChange,old,new,rate]
      split <;> simp
    simp [testChange,eq,eq']
  rw [← X.sum_on_groups _ pair,Fintype.sum_prod_type]
  apply Finset.sum_nonpos
  intro v _
  change (∑ i, if X.A v i ≠ U v i then (N).testWeight (.inl (v,i)) else 0) ≤ 0
  rw [← Finset.sum_filter]
  exact (tight_turn_decomposition (X.exchange v) (X.now.peak v) (peak v)).sum_nonpos
    (r := fun i => (N).testWeight (.inl (v,i))) (fun i j t =>
      Network.test_turn clear (show (N).edge (.inl (v,i)) (.inl (v,j)) from ⟨rfl,t⟩))

/-- The contribution of a singleton that is moved at a consistent
old center is the negative of a center turn. -/
theorem test_single (clear : ¬ (N).Collision)
    {j : Finset (Port n m)} (hj : j ∈ X.L.groups)
    (same : ∀ p ∈ j, X.A p.1 p.2 = X.c p)
    (single : ∃! p, p ∈ j ∧ U p.1 p.2 = true) :
    0 ≤ ∑ p ∈ j, X.testChange (N) U p := by
  obtain ⟨p,⟨hp,on⟩,uniq⟩ := X.now.single j hj
  obtain ⟨q,⟨hq,yes⟩,only⟩ := single
  have old (u) (hu : u ∈ j) (ne : u ≠ p) : X.A u.1 u.2 = false := by
    rw [same u hu]
    exact Bool.eq_false_iff.mpr fun h => ne (uniq u ⟨hu,h⟩)
  have new (u) (hu : u ∈ j) (ne : u ≠ q) : U u.1 u.2 = false :=
    Bool.eq_false_iff.mpr fun h => ne (only u ⟨hu,h⟩)
  have both (u) (hu : u ∈ j) (a : u ≠ p) (b : u ≠ q) : X.testChange (N) U u = 0 := by
    simp [testChange,old u hu a,new u hu b]
  by_cases e : p = q
  · subst q
    rw [Finset.sum_eq_single_of_mem p hp (fun u hu ne => both u hu ne ne)]
    simp [testChange,same p hp,on,yes]
  have neg (u) (hu : u ∈ j) : (N).testWeight (.inr u) = -(N).testWeight (.inl u) := by
    have wire : (N).mate (.inl u) = .inr u := ite_eq_left (show X.L.marked u from ⟨j,hj,hu⟩)
    rw [← wire]
    apply Network.test_pair clear
    change X.bits (.inl u) = X.bits ((N).mate (.inl u))
    rw [wire]
    exact same u hu
  have turn : (N).edge (.inr p) (.inr q) := by
    refine ⟨j,hj,hp,hq,?_⟩
    change X.c p ≠ X.c q
    rw [← same q hq,old q hq (Ne.symm e),on]
    decide
  have h := Network.test_turn clear turn
  rw [neg p hp,neg q hq] at h
  rw [← Finset.add_sum_erase _ _ hp,Finset.sum_eq_single_of_mem q
    (Finset.mem_erase.mpr ⟨(Ne.symm e),hq⟩)]
  · simp [testChange,same p hp,on,new p hp e,old q hq (Ne.symm e),yes]
    linarith
  intro u hu ne
  exact both u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1 ne

end Position
end TriangleFree.Search
