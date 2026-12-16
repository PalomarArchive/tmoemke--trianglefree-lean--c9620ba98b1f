-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyParitySites

@[expose] public section

/-!
Weight the occupancy table by the cost of each switch from the first
input. On the second input a switch has the opposite effect, since all
coordinates common to the inputs stay fixed. Prices may have either sign.
-/
namespace TriangleFree.Forest.Tag
open Finset Occupy
variable {l : ℕ} {S : Finset (Word l)} {F : Word l → ℚ} {X Y A C : Word l}
    {B : Finset (Finset (Fin l))} {i j : Fin l}

def switchPrices (X : Word l) (p : Fin l → ℚ) : Prices ℚ l :=
  fun a => if X a then p a else -p a

theorem switch_total (p : Fin l → ℚ)
    (fixed : ∀ a, X a = Y a → C a = Y a)
    (ineq : adjust F (switchPrices X p) X + adjust F (switchPrices X p) Y ≤
      adjust F (switchPrices X p) A + adjust F (switchPrices X p) C) :
    F X + F Y ≤ F A + F C - (∑ a, if A a ≠ X a then p a else 0) +
      (∑ a, if C a ≠ Y a then p a else 0) := by
  have first : pay (switchPrices X p) X - pay (switchPrices X p) A =
      ∑ a, if A a ≠ X a then p a else 0 := by
    rw [pay,pay,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold switchPrices
    cases X a <;> cases A a <;> simp [asScalar]
  have second : pay (switchPrices X p) C - pay (switchPrices X p) Y =
      ∑ a, if C a ≠ Y a then p a else 0 := by
    rw [pay,pay,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases h : X a = Y a
    · simp [fixed a h]
    unfold switchPrices
    cases u : X a <;> cases v : Y a <;> cases t : C a <;> simp [u,v,asScalar] at h ⊢
  unfold adjust at ineq
  linarith

theorem switch_bit (X : Word l) (i j a : Fin l) :
    flip X i j a ≠ X a ↔ a = i ∨ a = j := by
  unfold flip
  split
  next h => simp [h]
  next h => simp [h]

theorem parity (ex : Exchange S F) (hx : X ∈ S) (hy : Y ∈ S)
    (cover : ∀ a, a ∈ B.biUnion id ↔ X a ≠ Y a)
    (sep : Set.PairwiseDisjoint (B : Set (Finset (Fin l))) id)
    (small : ∀ U ∈ B, U.card ≤ 2) (one : {i} ∈ B) (p : Fin l → ℚ) :
    ∃ (j : Fin l) (A C : Word l), j ≠ i ∧ {j} ∈ B ∧ A ∈ S ∧ C ∈ S ∧
      (∀ a, X a = Y a → A a = X a ∧ C a = Y a) ∧
      (∀ a, {a} ∈ B → (A a ≠ X a ↔ a=i ∨ a=j) ∧ (C a ≠ Y a ↔ a=i ∨ a=j)) ∧
      (∀ U ∈ B, ∀ a ∈ U, ∀ b ∈ U, (A a ≠ X a ↔ A b ≠ X b) ∧
        (C a ≠ Y a ↔ C b ≠ Y b)) ∧
      F X + F Y ≤ F A + F C - (∑ a, if A a ≠ X a then p a else 0) +
        (∑ a, if C a ≠ Y a then p a else 0) := by
  have oi := sites_single sep one
  have di := (cover i).mp (mem_biUnion.mpr ⟨_,one,by simp⟩)
  have apart := sites_apart sep
  obtain ⟨j,ji,dj,oj,A,ha,C,hc,ea,ec,ineq⟩ :=
    exchange_lift (exchange_adjust ex (switchPrices X p)) hx hy apart (sites_differ cover) oi di
  have both (a : Fin l) (h : X a = Y a) : A a = X a ∧ C a = Y a := by
    have ne : ¬(a = i ∨ a = j) := by rintro (rfl|rfl) <;> contradiction
    have off := sites_common cover h
    rw [agree_outside ea off,agree_outside ec off]
    simp [flip,ne]
  refine ⟨j,A,C,ji,sites_partner cover small oj dj,ha,hc,both,?_,?_,
    switch_total p (fun a h => (both a h).2) ineq⟩
  · intro a h
    have off := sites_single sep h
    rw [agree_outside ea off,agree_outside ec off,switch_bit,switch_bit]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro U u a ha b hb
    exact ⟨sites_same apart small oi oj ea U u a ha b hb,
      sites_same apart small oi oj ec U u a ha b hb⟩

end TriangleFree.Forest.Tag
