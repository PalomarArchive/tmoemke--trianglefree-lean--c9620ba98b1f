-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Layout

@[expose] public section

/-!
The live prices consist of skew adjustments on ordinary wires
and one common charge per center. Balance cancels all of them,
including charges of centers with arbitrarily many surviving marks.
-/
namespace TriangleFree.Search.Layout
open scoped Classical

variable {P : Type*} (L : Layout P) {p q : P → ℝ}

def Legal (p : P → ℝ) : Prop :=
  ∃ σ : P → ℝ, (∀ a, σ (L.wire a) = -σ a) ∧ ∃ c : Finset P → ℝ,
    ∀ a, p a = σ a + ∑ g ∈ L.groups, if a ∈ g then c g else 0

theorem legal_skew (hp : ∀ a, p (L.wire a) = -p a) : L.Legal p :=
  ⟨p,hp,0,by simp⟩

theorem legal_zero : L.Legal 0 := L.legal_skew (by simp)

theorem legal_add (hp : L.Legal p) (hq : L.Legal q) : L.Legal (p+q) := by
  obtain ⟨σ,s,c,h⟩ := hp
  obtain ⟨τ,t,d,g⟩ := hq
  refine ⟨σ+τ,by intro a; simp only [Pi.add_apply,s,t,neg_add],c+d,fun a => ?_⟩
  simp only [Pi.add_apply,h,g]
  rw [add_add_add_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

private theorem group_payment (c : Finset P → ℝ) {a : P} {g : Finset P}
    (hg : g ∈ L.groups) (ha : a ∈ g) :
    (∑ h ∈ L.groups, if a ∈ h then c h else 0) = c g := by
  rw [Finset.sum_eq_single_of_mem g hg, ite_eq_left ha]
  intro j hj ne
  exact ite_eq_right (fun aj => Finset.disjoint_left.mp (L.apart j hj g hg ne) aj ha)

private theorem free_payment (c : Finset P → ℝ) {a : P} (ha : ¬L.marked a) :
    (∑ g ∈ L.groups, if a ∈ g then c g else 0) = 0 :=
  Finset.sum_eq_zero fun g hg => ite_eq_right (fun f => ha ⟨g,hg,f⟩)

theorem legal_of_constant
    (h : ∀ g ∈ L.groups, ∀ a ∈ g, ∀ b ∈ g, p a = p b)
    (skew : ∀ a, ¬L.marked a → p (L.wire a) = -p a) : L.Legal p := by
  let c (g : Finset P) := if hg : g ∈ L.groups then p (L.present g hg).choose else 0
  refine ⟨fun a => if L.marked a then 0 else p a,?_,c,?_⟩
  · intro a
    by_cases m : L.marked a
    · simp [L.marked_fixed m,m]
    have no : ¬L.marked (L.wire a) :=
      fun e => m ((L.inv a).symm.trans (L.marked_fixed e) ▸ e)
    simp [m,no,skew a m]
  intro a
  dsimp only
  by_cases m : L.marked a
  · rw [ite_eq_left m,zero_add]
    obtain ⟨g,hg,ha⟩ := m
    rw [L.group_payment c hg ha,show c g = p (L.present g hg).choose by simp [c,hg]]
    exact h g hg a ha _ (L.present g hg).choose_spec
  rw [ite_eq_right m,L.free_payment c m,add_zero]

theorem legal_iff :
    L.Legal p ↔ (∀ g ∈ L.groups, ∀ a ∈ g, ∀ b ∈ g, p a = p b) ∧
      (∀ a, ¬L.marked a → p (L.wire a) = -p a) := by
  refine ⟨?_,fun e => L.legal_of_constant e.1 e.2⟩
  rintro ⟨σ,anti,c,eq⟩
  constructor
  · intro g hg a ha b hb
    have zero (x) (hx : x ∈ g) : σ x = 0 := by
      have e := anti x
      rw [L.fixed g hg x hx] at e
      linarith
    rw [eq a,eq b,zero a ha,zero b hb,L.group_payment c hg ha,L.group_payment c hg hb]
  intro a m
  have no : ¬L.marked (L.wire a) :=
    fun e => m ((L.inv a).symm.trans (L.marked_fixed e) ▸ e)
  rw [eq a,eq (L.wire a),L.free_payment c m,L.free_payment c no,add_zero,add_zero,anti]

theorem legal_neg (hp : L.Legal p) : L.Legal (-p) := by
  obtain ⟨eq,anti⟩ := L.legal_iff.mp hp
  refine L.legal_of_constant (fun g hg a ha b hb => congrArg Neg.neg (eq g hg a ha b hb)) ?_
  intro a no
  simp only [Pi.neg_apply,anti a no]

theorem legal_sub (hp : L.Legal p) (hq : L.Legal q) : L.Legal (p-q) := by
  rw [sub_eq_add_neg]
  exact L.legal_add hp (L.legal_neg hq)

theorem cancel [Fintype P] {x : P → ℤ} (h : L.Legal p) (b : L.Balanced x) :
    price p x = 0 := by
  obtain ⟨σ,s,c,h⟩ := h
  have zero : price σ x = 0 := by
    simpa [price] using balanced_price L.inv 0 σ s x b.1
  unfold price at zero ⊢
  simp only [h,mul_add,Finset.sum_add_distrib,zero,zero_add,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g hg => ?_
  simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,← Finset.sum_mul,← Int.cast_sum,b.2 g hg,Int.cast_zero,zero_mul]

end TriangleFree.Search.Layout
