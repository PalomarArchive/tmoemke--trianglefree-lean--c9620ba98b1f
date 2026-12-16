-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCross
public import TriangleFree.WireStarTurn

@[expose] public section

namespace TriangleFree.Wiring
open Finset Signs
variable {m : ℕ} {X Y : Word m} {z : Fin m → ℤ} {f : Fin m → Fin m}
    {g : Finset (Fin m)} {A : Word 2}
namespace LocalTurn
variable (h : LocalTurn X Y z f)
namespace Placement
variable (P : Placement X Y f g A) {E : Type} [DecidableEq E]

theorem origin (labels : (∑ j, (A j).toNat) = (picked X ∩ g).card) :
    ∑ j, bit (A j) = ∑ i ∈ g, bit (X i) := by
  have eq : picked X ∩ g = g.filter fun i => X i = true := by ext; simp [and_comm]
  rw [eq,card_filter] at labels
  have bit_eq (u : Bool) : bit u = (u.toNat : ℚ) := by cases u <;> simp [bit]
  rw [sum_congr rfl (fun i _ => bit_eq (A i)),← Nat.cast_sum,labels,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by cases X i <;> simp [bit]

omit [DecidableEq E] in
theorem slotTags [Nonempty E] (t : Fin m → E) :
    ∃ s : Fin 2 → E, ∀ i ∈ exits X Y f g, s (P.slot i) = t i := by
  classical
  let e : ↥(exits X Y f g) → Fin 2 := fun i => P.slot i.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext (P.inj (Subtype.property _)
    (Subtype.property _) eq)
  exact ⟨Function.extend e (fun i => t i.val) (fun _ => Classical.arbitrary _),
    fun i hi => inj.extend_apply _ _ ⟨i,hi⟩⟩

/- One placement works before a trail subcollection is chosen. Internal
turns must stay intact. The tags outside this group are unrestricted. -/
include h in
theorem hybrid (labels : (∑ j, (A j).toNat) = (picked X ∩ g).card)
    (t : Fin m → E) (s : Fin 2 → E)
    (pair : ∀ i ∈ g, X i ≠ Y i → f i ∈ g → t (f i) = t i)
    (matchSlot : ∀ i ∈ exits X Y f g, s (P.slot i) = t i) (J : Finset E) :
    ∑ j, bit (blend A P.nextWord s J j) = ∑ i ∈ g, bit (blend X Y t J i) := by
  let a := diff X (blend X Y t J)
  have off : ∀ i, X i = Y i → a i = 0 := by
    intro i hi
    simp [a,diff,blend,hi]
  have opp : ∀ i ∈ g, X i ≠ Y i → f i ∈ g → a (f i) = -a i := by
    intro i hi ci fi
    obtain ⟨u,v,_⟩ := h.turn i ci
    by_cases mem : t i ∈ J <;> simp [a,diff,blend,pair i hi ci fi,mem,u,v]
  let b := diff A (blend A P.nextWord s J)
  have trim : ∑ j, b j = ∑ j ∈ P.used, b j := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp [b,diff,blend,nextWord,hj]
  have eq : ∑ j, b j = ∑ i ∈ g, a i := by
    rw [trim,used,sum_image P.inj,h.reduce g a off opp]
    refine sum_congr rfl fun i hi => ?_
    simp only [b,diff,blend,P.next_at hi,P.bit_eq _ hi,matchSlot i hi,a]
  simp only [a,b,diff,sum_sub_distrib] at eq
  rw [origin labels] at eq
  exact sub_left_inj.mp eq

end Placement

/- All the crossing data can be chosen from this one star.
The initial slot order is prescribed, including at a group with one
occupied position. The placement is independent of the trail labels. -/
include h in
theorem route (labels : (∑ j, (A j).toNat) = (picked X ∩ g).card) :
    ∃ P : Placement X Y f g A,
      (∀ j, |P.signal z j| = |diff A P.nextWord j|) ∧
      (∑ j, P.signal z j) = ∑ i ∈ g, (z i : ℚ) ∧
      ∀ {E : Type} [DecidableEq E] [Nonempty E] (t : Fin m → E),
        (∀ i ∈ g, X i ≠ Y i → f i ∈ g → t (f i) = t i) →
        ∃ s : Fin 2 → E, (∀ i ∈ exits X Y f g, s (P.slot i) = t i) ∧
          ∀ J : Finset E, ∑ j, bit (blend A P.nextWord s J j) = ∑ i ∈ g, bit (blend X Y t J i) := by
  obtain ⟨P⟩ := h.placement labels
  refine ⟨P,P.magnitude h,P.signal_sum h,?_⟩
  intro E _ _ t pair
  obtain ⟨s,hs⟩ := P.slotTags t
  exact ⟨s,hs,P.hybrid h labels t s pair hs⟩

end LocalTurn
end TriangleFree.Wiring
