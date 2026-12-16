-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Preserved
public import TriangleFree.Tariff

@[expose] public section

/-!
A live price can be expressed on the original gate as a skew wire
price plus row charges. Only rows carried by live centers receive a
charge. The equality holds for all original words, even away from
the maximizing fibers.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual
open scoped Classical

variable {n m : ℕ} {W : Wires n m} {L : Layout (Port n m)} {f : MapAt n m}
    {H : Family n m} {p : Port n m → ℝ}

theorem Legal.charge_eq {P : Type*} {L : Layout P} {p : P → ℝ} {σ : P → ℝ} {c : Finset P → ℝ}
    (anti : ∀ a, σ (L.wire a) = -σ a)
    (rate : ∀ a, p a = σ a + ∑ g ∈ L.groups, if a ∈ g then c g else 0)
    {g : Finset P} (hg : g ∈ L.groups)
    {a : P} (ha : a ∈ g) : p a = c g := by
  have zero := anti a
  rw [L.fixed g hg a ha] at zero
  rw [rate a,show σ a = 0 by linarith,zero_add,Finset.sum_eq_single_of_mem g hg,ite_eq_left ha]
  intro j hj ne
  exact ite_eq_right (fun aj => Finset.disjoint_left.mp (L.apart j hj g hg ne) aj ha)

namespace Frame
variable (E : Frame W H L f)

theorem group_score {g : Finset (Port n m)} (hg : g ∈ L.groups)
    (v : Fin n) (X : Word m) :
    (∑ i, if (v,i) ∈ g then indicator (f v X i) else 0) =
      (rowScore (g.image E.lab) v X : ℝ) := by
  have inj : Set.InjOn E.lab ↑g := fun a ha b hb =>
    E.inj a b (L.live_mark hg ha) (L.live_mark hg hb)
  rw [rowScore,Finset.sum_image inj]
  have raw (i : Fin m) :
      (if (v,i) ∈ g then indicator (f v X i) else 0 : ℝ) =
      ∑ a ∈ g, if (v,i) = a then indicator (f v X i) else 0 := by
    rw [Finset.sum_ite_eq]
  simp only [raw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  rintro ⟨w,j⟩ h
  have live := L.live_mark hg h
  rw [E.gate _ live]
  by_cases eq : v = w
  · subst w
    simp only [Prod.mk.injEq,true_and,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
      test,E.reads _ live X,indicator]
    split <;> simp only [ZMod.val_one,ZMod.val_zero,Nat.cast_one,Nat.cast_zero]
  simp [eq]

theorem distribute (c : Finset (Port n m) → ℝ) (v : Fin n) (X : Word m) :
    (∑ r ∈ H, (∑ g ∈ L.groups, if r = g.image E.lab then c g else 0) *
      rowScore r v X) = ∑ g ∈ L.groups, c g * rowScore (g.image E.lab) v X := by
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_ite_eq',ite_eq_left (E.old g hg)]

theorem payment (orig : Preserved W L f) (legal : L.Legal p)
    (pos : ∀ a, L.marked a → 0 ≤ p a) :
    ∃ (π : Port n m → ℝ) (fee : Row n m → ℝ), (∀ a, π (W.rev a) = -π a) ∧
      (∀ r ∈ H, 0 ≤ fee r) ∧
      (∀ r ∈ H, fee r ≠ 0 → ∃ g ∈ L.groups, g.image E.lab = r ∧ ∃ a ∈ g, p a ≠ 0) ∧
      (∀ g ∈ L.groups, ∀ a ∈ g, fee (g.image E.lab) = p a) ∧
      ∀ v X, priceScore p v (f v X) = priceScore π v X + ∑ r ∈ H, fee r * rowScore r v X := by
  obtain ⟨σ,anti,c,rate⟩ := legal
  refine ⟨σ,fun r => ∑ g ∈ L.groups, if r = g.image E.lab then c g else 0,
    orig.skew anti,?_,?_,?_,?_⟩
  · intro r _
    refine Finset.sum_nonneg fun g hg => ?_
    obtain ⟨a,ha⟩ := L.present g hg
    split
    · rw [← Legal.charge_eq anti rate hg ha]
      exact pos a ⟨g,hg,ha⟩
    exact le_rfl
  · intro r _ ne
    obtain ⟨g,hg,z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨a,ha⟩ := L.present g hg
    split at z
    · next eq =>
      exact ⟨g,hg,eq.symm,a,ha,fun h => z ((Legal.charge_eq anti rate hg ha).symm.trans h)⟩
    contradiction
  · intro g hg a ha
    dsimp only
    rw [Finset.sum_eq_single_of_mem g hg,ite_eq_left rfl,Legal.charge_eq anti rate hg ha]
    intro j hj ne
    apply ite_eq_right
    intro eq
    have mem := Finset.mem_image_of_mem E.lab ha
    rw [eq] at mem
    obtain ⟨b,hb,h⟩ := Finset.mem_image.mp mem
    have e := E.inj b a (L.live_mark hj hb) (L.live_mark hg ha) h
    exact Finset.disjoint_left.mp (L.apart j hj g hg ne) hb (e.symm ▸ ha)
  intro v X
  rw [E.distribute,← orig.ordinary anti v X]
  simp only [priceScore,rate,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [← E.group_score hg,Finset.mul_sum]
  simp only [ite_mul,zero_mul,mul_ite,mul_zero]

end Frame
end TriangleFree.Search.Layout
