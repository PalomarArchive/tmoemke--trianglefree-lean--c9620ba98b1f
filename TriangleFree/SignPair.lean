-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignOrbit

@[expose] public section

/-!
Prescribed disjoint pairs can all be kept when completing a pairing in
each even fiber. The two pairings used for orientation are independent.
-/

namespace TriangleFree.Signs
open Finset
variable {P A : Type*}

structure Prescription (R : P → P → Prop) : Prop where
  swap : ∀ {p q}, R p q → R q p
  free : ∀ {p q}, R p q → p ≠ q
  unique : ∀ {p q r}, R p q → R p r → q = r

namespace Prescription
variable {R : P → P → Prop} (hR : Prescription R)
include hR

theorem take_pair {s : Finset P} (hs : Even s.card) (hne : s.Nonempty) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ (∀ r ∈ s, R p r → q = r) ∧
        ∀ r ∈ s, R q r → p = r := by
  by_cases e : ∃ p ∈ s, ∃ q ∈ s, R p q
  · obtain ⟨p,hp,q,hq,pq⟩ := e
    exact ⟨p,hp,q,hq,hR.free pq,fun _ _ => hR.unique pq,fun _ _ => hR.unique (hR.swap pq)⟩
  have pos := card_pos.mpr hne
  obtain ⟨k,hk⟩ := hs
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < s.card by omega)
  exact ⟨p,hp,q,hq,pq,fun r hr h => False.elim (e ⟨p,hp,r,hr,h⟩),
    fun r hr h => False.elim (e ⟨q,hq,r,hr,h⟩)⟩

theorem pair_set (s : Finset P) (hs : Even s.card) :
    ∃ f : P → P, (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) ∧
      ∀ x ∈ s, ∀ y ∈ s, R x y → f x = y := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨p,hp,q,hq,pq,pu,qu⟩ := hR.take_pair hs hne
      let t := (s.erase p).erase q
      have qt : q ∈ s.erase p := mem_erase.mpr ⟨pq.symm,hq⟩
      have small : t ⊂ s := (erase_ssubset qt).trans (erase_ssubset hp)
      have ht : Even t.card := by
        rw [show t = (s.erase p).erase q from rfl, card_erase_of_mem qt, card_erase_of_mem hp,
          Nat.even_iff]
        rw [Nat.even_iff] at hs
        omega
      obtain ⟨f, hf, hr⟩ := ih t small ht
      let F (x : P) := if x = p then q else if x = q then p else f x
      have fp : F p = q := by simp [F]
      have fq : F q = p := by simp [F,pq.symm]
      have ft {x} (hx : x ∈ t) : F x = f x := by
        obtain ⟨xq,xh⟩ := mem_erase.mp hx
        simp [F,xq,(mem_erase.mp xh).1]
      refine ⟨F,?_,?_⟩
      · intro x hx
        by_cases xp : x = p
        · subst x
          rw [fp,fq]
          exact ⟨hq,rfl,pq.symm⟩
        by_cases xq : x = q
        · subst x
          rw [fq,fp]
          exact ⟨hp,rfl,pq⟩
        have xt : x ∈ t := mem_erase.mpr ⟨xq,mem_erase.mpr ⟨xp,hx⟩⟩
        obtain ⟨fx,inv,fr⟩ := hf x xt
        rw [ft xt, ft fx]
        exact ⟨small.1 fx, inv, fr⟩
      · intro x hx y hy xy
        by_cases xp : x = p
        · subst x
          exact fp.trans (pu y hy xy)
        by_cases xq : x = q
        · subst x
          exact fq.trans (qu y hy xy)
        have yp : y ≠ p := by
          rintro rfl
          exact xq (pu x hx (hR.swap xy)).symm
        have yq : y ≠ q := by
          rintro rfl
          exact xp (qu x hx (hR.swap xy)).symm
        have xt : x ∈ t := mem_erase.mpr ⟨xq,mem_erase.mpr ⟨xp,hx⟩⟩
        have yt : y ∈ t := mem_erase.mpr ⟨yq,mem_erase.mpr ⟨yp,hy⟩⟩
        exact (ft xt).trans (hr x xt y yt xy)
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact ⟨id,by simp,by simp⟩

theorem pair_fibers [Fintype P] [DecidableEq A] (a : P → A)
    (ev : ∀ i, Even (univ.filter fun p => a p = i).card)
    (same : ∀ p q, R p q → a p = a q) :
    ∃ f : Pairing P, (∀ p, a (f.mate p) = a p) ∧ ∀ p q, R p q → f.mate p = q := by
  choose F hf hr using fun i => hR.pair_set _ (ev i)
  have he (p : P) := hf (a p) p (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have eq (p : P) := (mem_filter.mp (he p).1).2
  let f : Pairing P := {
    mate x := F (a x) x
    inv x := by
      change F (a (F (a x) x)) (F (a x) x) = x
      rw [eq x]
      exact (he x).2.1
    free x := (he x).2.2 }
  exact ⟨f,eq,fun p q h => hr (a p) p (mem_filter.mpr ⟨mem_univ _,rfl⟩) q
    (mem_filter.mpr ⟨mem_univ _,(same p q h).symm⟩) h⟩

end Prescription
end TriangleFree.Signs
