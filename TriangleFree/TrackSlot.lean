-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackTrace
public import TriangleFree.TurnSlots
public import TriangleFree.WireHybrid

@[expose] public section

/-! Give each crossing a fixed physical slot, using the same placement
as the vertex reader. Internally paired ends both use position zero.
They cancel separately for every union of whole trails. -/
namespace TriangleFree.Wiring.LocalTurn
open Finset
open scoped Classical
variable {r m : ℕ} {X Y : Word r} {f : Fin r → Fin r} {z : Fin r → ℤ}
    {g : Finset (Fin r)} {A : Word 2}

noncomputable def trackSlot (X Y : Word r) (f : Fin r → Fin r) (g : Finset (Fin r))
    (A : Word 2) (i : Fin r) : Fin 2 :=
  if f i ∈ g then 0 else
    if h : Nonempty (Placement X Y f g A) then (Classical.choice h).slot i else 0

noncomputable def selected (X Y : Word r) (f : Fin r → Fin r) (g : Finset (Fin r)) (A : Word 2)
    (z : Fin r → ℤ) (i : Fin r) (b : Fin 2) : ℤ :=
  if X i ≠ Y i ∧ trackSlot X Y f g A i = b then -z i else 0

variable (h : LocalTurn X Y z f) (labels : (∑ j, (A j).toNat) = (picked X ∩ g).card)
    (t : Fin r → Fin m)
    (pair : ∀ i ∈ g, X i ≠ Y i → f i ∈ g → t (f i) = t i)

include h labels pair

theorem selected_sum (J : Finset (Fin m)) (b : Fin 2) :
    let P := Classical.choice (h.placement labels)
    ((∑ i ∈ g, if t i ∈ J then selected X Y f g A z i b else 0 : ℤ) : ℚ) =
      -(∑ i ∈ exits X Y f g, if t i ∈ J ∧ P.slot i = b then (z i : ℚ) else 0) := by
  let P := Classical.choice (h.placement labels)
  let a := fun i => ((if t i ∈ J then selected X Y f g A z i b else 0 : ℤ) : ℚ)
  have off : ∀ i, X i = Y i → a i = 0 := by
    intro i eq
    simp [a,selected,eq]
  have opp : ∀ i ∈ g, X i ≠ Y i → f i ∈ g → a (f i) = -a i := by
    intro i hi ne hg
    obtain ⟨p,q,inv,rev⟩ := h.turn i ne
    have neq : X (f i) ≠ Y (f i) := by rw [p,q]; exact ne.symm
    have here : trackSlot X Y f g A i = 0 := ite_eq_left hg
    have there : trackSlot X Y f g A (f i) = 0 := ite_eq_left (inv.symm ▸ hi)
    by_cases hj : t i ∈ J <;> by_cases hb : (0 : Fin 2) = b <;>
      simp only [a,pair i hi ne hg,selected,here,there,ne,neq,ne_eq,not_false_eq_true,true_and,hj,hb,↓reduceIte,
        rev,neg_neg,Int.cast_neg,Int.cast_zero,neg_zero]
  dsimp only
  rw [Int.cast_sum,h.reduce g a off opp,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨_,ne,out⟩ := mem_filter.mp hi
  have eq : trackSlot X Y f g A i = P.slot i := by
    rw [trackSlot,ite_eq_right out,dite_eq_left (h.placement labels)]
  change a i = -(if t i ∈ J ∧ P.slot i = b then (z i : ℚ) else 0)
  by_cases hj : t i ∈ J <;> by_cases hb : P.slot i = b <;> simp [a,selected,eq,ne,hj,hb]

theorem selected_hybrid [Nonempty (Fin m)] (J : Finset (Fin m)) :
    ∃ W : Word 2, (∑ b, bit (W b)) = (∑ i ∈ g, bit (blend X Y t J i)) ∧
      ∀ b, ((W b).toNat : ZMod 2) - (A b).toNat =
        ((∑ i ∈ g, if t i ∈ J then selected X Y f g A z i b else 0 : ℤ) : ZMod 2) := by
  let P := Classical.choice (h.placement labels)
  obtain ⟨s,hs⟩ := P.slotTags t
  refine ⟨_,P.hybrid h labels t s pair hs J,?_⟩
  intro b
  have eq := h.selected_sum labels t pair J b
  change _ = -(∑ i ∈ exits X Y f g, if t i ∈ J ∧ P.slot i = b then (z i : ℚ) else 0) at eq
  by_cases hb : b ∈ P.used
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    rw [sum_eq_single_of_mem i hi] at eq
    · have eq' : (∑ j ∈ g, if t j ∈ J then selected X Y f g A z j (P.slot i) else 0) =
          -(if t i ∈ J then z i else 0) := by
        apply Int.cast_injective (α := ℚ)
        simpa only [and_true,Int.cast_neg,Int.cast_ite,Int.cast_zero] using eq
      rw [eq',blend,hs i hi,P.next_at hi,P.bit_eq _ hi]
      have ne := (mem_filter.mp hi).2.1
      rcases h.active i ne with unit|unit <;> by_cases hit : t i ∈ J <;>
        cases a : X i <;> cases b : Y i <;> simp [unit,hit,a,b] at ne ⊢
    intro j hj ne
    exact ite_eq_right (fun k => ne (P.inj hj hi k.2))
  rw [sum_eq_zero (fun i hi => ite_eq_right (fun k => hb (mem_image.mpr ⟨i,hi,k.2⟩))),
    neg_zero] at eq
  rw [Int.cast_eq_zero.mp eq]
  simp [blend,Placement.nextWord,hb]

omit pair in
theorem selected_signal (b : Fin 2) :
    ((∑ i ∈ g, selected X Y f g A z i b : ℤ) : ℚ) = -slotSignal X Y z f g A b := by
  have eq := h.selected_sum labels (fun _ => (0 : Fin 1)) (by intros; rfl) univ b
  simpa only [mem_univ,true_and,↓reduceIte,slotSignal,dite_eq_left (h.placement labels),
    Placement.signal] using eq

end TriangleFree.Wiring.LocalTurn
