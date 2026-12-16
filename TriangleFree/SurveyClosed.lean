-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SurveyNet
public import TriangleFree.TurnDemand
public import TriangleFree.FilterBase

@[expose] public section

/-! A scan of a coherent transcript gives every net on a covered component.
It suffices to check their total once, without enumerating selections. -/
namespace TriangleFree.Graph
open Visible Finset
variable {n m : ℕ} (G : Graph n m) (s : Finset (Fin n × Star m))
  (L : Fin n → Fin n → Bool) (C : Finset (Fin n)) (M N : Word m)

def sumAt (f : Fin n → Star m → ℤ) (x : Fin n) : ℤ :=
  ∑ p ∈ s.filter (fun p => p.1 = x), f x p.2

theorem sumAt_eq (f : Fin n → Star m → ℤ) {x : Fin n} {a : Star m}
    (coh : Query.Coherent s) (h : (x,a) ∈ s) : sumAt s f x = f x a := by
  classical
  have e : s.filter (fun p => p.1 = x) = {(x,a)} := by
    ext ⟨y,b⟩
    simp only [mem_filter,mem_singleton,Prod.mk.injEq]
    exact ⟨fun ⟨hb,r⟩ => ⟨r,coh _ _ _ (r ▸ hb) h⟩,
      by rintro ⟨rfl,rfl⟩; exact ⟨h,rfl⟩⟩
  rw [sumAt,e,sum_singleton]

def checkGroup : Bool :=
  if C ⊆ queries s then
    let d := G.scanDegree L C M N
    let z := sumAt s (G.scanNet L M)
    decide ((C.filter (fun x => d x % 2 = 1)).card ≤ 2 ∧
      (∀ x ∈ C, (d x % 2 = 1 → z x = 1 ∨ z x = -1) ∧ (d x % 2 ≠ 1 → z x = 0)) ∧
      (∑ x ∈ C, z x) = 0)
  else true

variable {L} {R : Fin n → Fin n → Prop} {A : Finset (Fin n)}

theorem checkGroup_iff (coh : Query.Coherent s)
    (hl : (fun x y => L x y = true) = Link R A) :
    G.checkGroup s L C M N = true ↔
    ((∀ x ∈ C, innerQuery s x) →
      (oddVerts (G.paint M) (G.paint N) (Link R A) C).card ≤ 2 ∧
      ∀ x ∈ C, ∀ a, (x,a) ∈ s →
        let z := G.reportNet M R A x a
        let d := multi (G.paint M) (G.paint N) (Link R A) C x
        (Odd d → z = 1 ∨ z = -1) ∧ (¬Odd d → z = 0)) ∧
    (∀ f : Fin n → Star m, (∀ x ∈ C, (x,f x) ∈ s) →
      ∑ x ∈ C, G.reportNet M R A x (f x) = 0) := by
  have cov : C ⊆ queries s ↔ ∀ x ∈ C, innerQuery s x := by
    simp only [Finset.subset_iff, mem_queries]
  have z {x : Fin n} {a : Star m} (h : (x,a) ∈ s) :
      sumAt s (G.scanNet L M) x = G.reportNet M R A x a := by
    rw [sumAt_eq s _ coh h,G.scanNet_eq hl]
  have total (f : Fin n → Star m) (h : ∀ x ∈ C, (x,f x) ∈ s) :
      ∑ x ∈ C, sumAt s (G.scanNet L M) x = ∑ x ∈ C, G.reportNet M R A x (f x) :=
    sum_congr rfl fun x hx => z (h x hx)
  unfold checkGroup
  split
  · next hc =>
      have hit := cov.mp hc
      have read (x) (hx : x ∈ C) := answer_mem (hit x hx)
      simp only [decide_eq_true_eq,G.scanDegree_eq hl,oddVerts,Nat.odd_iff]
      constructor
      · rintro ⟨two,net,bal⟩
        refine ⟨fun _ => ⟨two,?_⟩,fun f hf => (total f hf).symm.trans bal⟩
        intro x hx a ha
        rw [← z ha]
        exact net x hx
      · rintro ⟨pair,bal⟩
        refine ⟨(pair hit).1,?_,(total _ read).trans (bal _ read)⟩
        intro x hx
        rw [z (read x hx)]
        exact (pair hit).2 x hx _ (read x hx)
  · next hc =>
      exact iff_of_true rfl ⟨fun h => (hc (cov.mpr h)).elim,
        fun f h => (hc (cov.mpr fun x hx => ⟨f x,h x hx⟩)).elim⟩

end TriangleFree.Graph
