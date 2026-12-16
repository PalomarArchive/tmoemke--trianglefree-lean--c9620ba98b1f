-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.QueryRows

@[expose] public section

/-! Interpretation of all matrix rows. In particular, zero homogeneous
mass cannot hide a nonzero projected direction. -/
namespace TriangleFree.Query
open Finset
variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
  {k m : ℕ} {D : Spec V A m} {M : Word m}

structure Weights (D : Spec V A m) (k : ℕ) (p : Finset (V × A) → ℚ) : Prop where
  nonneg : ∀ s, s.card ≤ k → 0 ≤ p s
  sound : ∀ s, s.card ≤ k → 0 < p s → D.legal s
  step : ∀ s, s.card < k → ∀ v, ∑ a, p (insert (v,a) s) = p s

theorem signs_iff (x : ℚ) : (∀ b, dir b * x ≤ 0) ↔ x = 0 := by
  constructor
  · intro h
    exact le_antisymm (by simpa [dir] using h false) (by simpa [dir] using h true)
  · rintro rfl b
    simp

theorem matrix_iff (D : Spec V A m) (M : Word m) (k : ℕ) (y : Vec m) (z : Vec (dim V A k)) :
    (D.matrix M k).Holds y z ↔
      Weights D k (z ∘ index k) ∧ y = gain D M (z ∘ index k) := by
  classical
  rw [row_iff]
  constructor
  · intro h
    refine ⟨⟨fun s hs => ?_, fun s hs hp => ?_, fun s hs v => ?_⟩, ?_⟩
    · simpa [edge, aux] using h (.inl ⟨s,hs⟩)
    · by_contra hn
      apply hp.not_ge
      simpa [edge,aux,hn] using h (.inr (.inl ⟨s,hs⟩))
    · apply sub_eq_zero.mp
      apply (signs_iff _).mp
      intro b
      simpa only [edge, aux, ite_eq_left hs, dot_zero, zero_add, dot_scale, dot_marginal, Function.comp_apply]
        using h (.inr (.inr (.inl (⟨s,hs.le⟩,v,b))))
    · funext i
      apply sub_eq_zero.mp
      apply (signs_iff _).mp
      intro b
      simpa only [edge, aux, dot_scale, dot_δ, dot_neg, dot_output, mul_add, mul_neg, sub_eq_add_neg]
        using h (.inr (.inr (.inr (i,b))))
  · rintro ⟨hp,rfl⟩ (s | s | ⟨s,v,b⟩ | ⟨i,b⟩)
    · simpa [edge,aux] using hp.nonneg _ s.property
    · by_cases hs : D.legal s.val
      · simp [edge,aux,hs]
      · simpa [edge,aux,hs] using le_of_not_gt (mt (hp.sound _ s.property) hs)
    · by_cases lt : s.val.card < k
      · have step := hp.step _ lt v
        simp only [Function.comp_apply] at step
        simp [edge,aux,lt,step]
      · simp [edge,aux,lt]
    · simp [edge,aux]

theorem projects_iff (D : Spec V A m) (M : Word m) (k : ℕ) (hk : 0 < k) (y : Vec m) :
    (D.matrix M k).Projects y ↔ ∃ p, Weights D k p ∧ y = gain D M p := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_,(matrix_iff _ _ _ _ _).mp h⟩
  · rintro ⟨p,hp,rfl⟩
    let z : Vec (dim V A k) := fun i => p ((Fintype.equivFin (Cell V A k)).symm i).val
    have eq (s : Finset (V × A)) (hs : s.card ≤ k) : (z ∘ index k) s = p s := by
      simp [z,index,hs]
    refine ⟨z,(matrix_iff _ _ _ _ _).mpr ⟨⟨fun s hs => ?_,fun s hs => ?_,fun s hs v => ?_⟩,?_⟩⟩
    · rw [eq s hs]
      exact hp.nonneg _ hs
    · rw [eq s hs]
      exact hp.sound _ hs
    · rw [eq s hs.le,← hp.step s hs v]
      exact sum_congr rfl fun a _ => eq _ ((card_insert_le _ _).trans hs)
    · funext i
      exact sum_congr rfl fun a _ => congrArg (_ * ·) (eq {(D.read i,a)} (by simp; omega)).symm

variable {p : Finset (V × A) → ℚ}

omit [Fintype V] in
theorem Weights.le_parent (h : Weights D k p) {s : Finset (V × A)} (hs : s.card < k)
    (v : V) (a : A) : p (insert (v,a) s) ≤ p s := by
  rw [← h.step _ hs v]
  exact single_le_sum (f := fun b => p (insert (v,b) s))
    (fun b _ => h.nonneg _ ((card_insert_le _ _).trans hs)) (mem_univ a)

omit [Fintype V] in
theorem Weights.zero (h : Weights D k p) (hz : p ∅ = 0) (s : Finset (V × A))
    (hs : s.card ≤ k) : p s = 0 := by
  induction s using Finset.induction_on with
  | empty => exact hz
  | @insert x s hn ih =>
    rw [card_insert_of_notMem hn] at hs
    exact le_antisymm ((h.le_parent hs x.1 x.2).trans (ih (by omega)).le)
      (h.nonneg _ ((card_insert_le _ _).trans hs))

def Sound (D : Spec V A m) (P : Law V A k) : Prop :=
  ∀ s, s.card ≤ k → 0 < P.mass s → D.allow s

def Weights.normalize (h : Weights D k p) (pos : 0 < p ∅) : Law V A k where
  mass s := p s / p ∅
  nonneg s hs := div_nonneg (h.nonneg _ hs) pos.le
  unit := div_self pos.ne'
  step s hs v := by simp only [div_eq_mul_inv, ← sum_mul]; rw [h.step s hs v]
  conflict s hs v a b ha hb ne := by
    have hz : p s ≤ 0 := le_of_not_gt fun hp => ne ((h.sound s hs hp).1 v a b ha hb)
    rw [le_antisymm hz (h.nonneg _ hs), zero_div]

omit [Fintype V] in
theorem Weights.sound_normalize (h : Weights D k p) (pos : 0 < p ∅) :
    Sound D (h.normalize pos) := by
  intro s hs hp
  exact (h.sound s hs ((div_pos_iff_of_pos_right pos).mp hp)).2

theorem normalized {y : Vec m} (hk : 0 < k) (hy : (D.matrix M k).Projects y) :
    y = 0 ∨ ∃ (t : ℚ) (P : Law V A k), 0 < t ∧ Sound D P ∧ y = t • gain D M P.mass := by
  obtain ⟨p,h,rfl⟩ := (projects_iff D M k hk y).mp hy
  rcases (h.nonneg ∅ (by simp)).eq_or_lt with hz | pos
  · left
    funext i
    exact sum_eq_zero fun a _ => by rw [h.zero hz.symm _ (by simp; omega), mul_zero]
  · right
    refine ⟨_,h.normalize pos,pos,h.sound_normalize pos,?_⟩
    funext i
    simp only [gain,Pi.smul_apply,smul_eq_mul,mul_sum,Weights.normalize]
    apply sum_congr rfl
    intro a _
    rw [mul_left_comm, mul_div_cancel₀ _ pos.ne']

end TriangleFree.Query
