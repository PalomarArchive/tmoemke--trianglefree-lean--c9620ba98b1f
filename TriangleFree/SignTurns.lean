-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignPair

@[expose] public section

/-!
Color and orientation give two balanced unit coordinates on the unpaired
incidences at a site. Every remaining incidence has one opposite in both
coordinates. Removing such a pair preserves the two balances.
-/
namespace TriangleFree.Signs
open Finset
variable {P : Type*}

structure Units (s : Finset P) (r : P → ℤ) : Prop where
  unit : ∀ p ∈ s, r p = 1 ∨ r p = -1
  balance : ∑ p ∈ s, r p = 0

variable {s : Finset P} {r z : P → ℤ} {R : P → P → Prop}

theorem Units.opposite (hr : Units s r) (hz : Units s z) (p : P) (hp : p ∈ s) :
    ∃ q ∈ s, r q = -r p ∧ z q = -z p := by
  by_contra hn
  let f (q : P) := r p * r q + z p * z q
  have pos : 0 < ∑ q ∈ s, f q := by
    refine sum_pos' ?_ ⟨p,hp,?_⟩
    · intro q hq
      have hh : ¬(r q = -r p ∧ z q = -z p) := fun h => hn ⟨q,hq,h⟩
      rcases hr.unit p hp with h | h <;> rcases hz.unit p hp with k | k <;>
        simp only [f,h,k,neg_mul,one_mul] at hh ⊢ <;>
        have := hr.unit q hq <;> have := hz.unit q hq <;> omega
    · rcases hr.unit p hp with h | h <;> rcases hz.unit p hp with k | k <;>
        unfold f <;> rw [h,k] <;> decide
  unfold f at pos
  rw [sum_add_distrib,← mul_sum,← mul_sum,hr.balance,hz.balance,mul_zero,mul_zero,add_zero] at pos
  exact lt_irrefl _ pos

theorem Units.remove [DecidableEq P] (hr : Units s r)
    {p q : P} (hp : p ∈ s) (hq : q ∈ s) (ne : p ≠ q) (e : r q = -r p) :
    Units ((s.erase p).erase q) r := by
  refine ⟨fun i hi => hr.unit i (mem_of_mem_erase (mem_of_mem_erase hi)),?_⟩
  have eq := sum_erase_add _ r (mem_erase.mpr ⟨ne.symm,hq⟩ : q ∈ s.erase p)
  have old := sum_erase_add s r hp
  have := hr.balance
  omega

theorem Units.start (hr : Units s r) (hz : Units s z)
    (hR : Prescription R)
    (compatible : ∀ p ∈ s, ∀ q ∈ s, R p q → r q = -r p ∧ z q = -z p)
    (hne : s.Nonempty) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ (∀ t ∈ s, R p t → q = t) ∧
        (∀ t ∈ s, R q t → p = t) ∧ r q = -r p ∧ z q = -z p := by
  by_cases e : ∃ p ∈ s, ∃ q ∈ s, R p q
  · obtain ⟨p,hp,q,hq,pq⟩ := e
    exact ⟨p,hp,q,hq,hR.free pq,fun _ _ => hR.unique pq,fun _ _ => hR.unique (hR.swap pq),
      compatible p hp q hq pq⟩
  obtain ⟨p,hp⟩ := hne
  obtain ⟨q,hq,d,t⟩ := hr.opposite hz p hp
  have pq : p ≠ q := by
    rintro rfl
    have := hr.unit p hp
    omega
  exact ⟨p,hp,q,hq,pq,fun a ha h => False.elim (e ⟨p,hp,a,ha,h⟩),
    fun a ha h => False.elim (e ⟨q,hq,a,ha,h⟩),d,t⟩

end TriangleFree.Signs
