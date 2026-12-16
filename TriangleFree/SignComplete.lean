-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignTurns

@[expose] public section

/-!
Extend the specified turns by removing opposite pairs. If a prescribed
turn remains, remove one of those first. All unused positions are fixed.
-/
namespace TriangleFree.Signs
open Finset
variable {P : Type*} {s : Finset P} {r z : P → ℤ} {R : P → P → Prop}

theorem Units.complete (red : Units s r) (blue : Units s z)
    (hR : Prescription R)
    (compatible : ∀ p ∈ s, ∀ q ∈ s, R p q → r q = -r p ∧ z q = -z p) :
    ∃ f : P → P, (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x ∧
       r (f x) = -r x ∧ z (f x) = -z x) ∧
      ∀ x ∈ s, ∀ y ∈ s, R x y → f x = y := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨p,hp,q,hq,pq,pu,qu,rq,zq⟩ := red.start blue hR compatible hne
      let t := (s.erase p).erase q
      have qt : q ∈ s.erase p := mem_erase.mpr ⟨pq.symm,hq⟩
      have small : t ⊂ s := (erase_ssubset qt).trans (erase_ssubset hp)
      obtain ⟨f, hf, hr⟩ := ih t small (red.remove hp hq pq rq) (blue.remove hp hq pq zq)
        (fun a ha b hb => compatible a (small.1 ha) b (small.1 hb))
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
          exact ⟨hq,rfl,pq.symm,rq,zq⟩
        by_cases xq : x = q
        · subst x
          rw [fq,fp]
          exact ⟨hp,rfl,pq,by rw [rq,neg_neg],by rw [zq,neg_neg]⟩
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

end TriangleFree.Signs
