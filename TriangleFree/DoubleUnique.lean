-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleStep

@[expose] public section

/-!
Two equal stored values determine the same word once the ordinary
coordinates are fixed. On a certified block one needs the additional
counts only for centers outside the block. The forward stack theorem
permits all centers at once.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ} {U V : Assignment n m}
    {L : Layout (Port n m)} {E : Finset (Finset (Port n m))}

namespace Layout.FreeRegular

theorem equal_of_balanced (reg : L.FreeRegular S G E)
    (hu : accepts S U) (hv : accepts S V) (tie : eval U G = eval V G)
    (wire : ∀ p, change U V p = change U V (L.wire p))
    (sum : ∀ g ∈ L.groups, g ∉ E → ∑ p ∈ g, change U V p = 0) : U = V := by
  have pair := Changes.pair U V hu hv (G := G)
  rw [tie,sub_self] at pair
  funext v i
  have even := reg _ pair wire sum (v,i)
  simp only [change,Int.even_iff] at even
  cases a : U v i <;> cases b : V v i <;> simp [a,b] at even ⊢

theorem equal_of_fixed (reg : L.FreeRegular S G E)
    (hu : accepts S U) (hv : accepts S V) (tie : eval U G = eval V G)
    (fixed : ∀ p : Port n m, L.wire p ≠ p → U p.1 p.2 = V p.1 p.2)
    (sum : ∀ g ∈ L.groups, g ∉ E → ∑ p ∈ g, change U V p = 0) : U = V := by
  refine reg.equal_of_balanced hu hv tie ?_ sum
  intro p
  by_cases eq : L.wire p = p
  · rw [eq]
  have ne : L.wire (L.wire p) ≠ L.wire p := L.inv.injective.ne eq
  simp only [change,fixed p eq,fixed _ ne,sub_self]

theorem local_unique (reg : L.FreeRegular S G E)
    {A : Assignment n m} (base : accepts S A) {v : Fin n} {U V : Word m}
    (hu : U ∈ S v) (hv : V ∈ S v) (tie : G v U = G v V)
    (fixed : ∀ i, L.wire (v,i) ≠ (v,i) → U i = V i)
    (sum : ∀ g ∈ L.groups, g ∉ E →
      ∑ p ∈ g, (if p.1 = v then ((if U p.2 then (1 : ℤ) else 0) -
        (if V p.2 then 1 else 0)) else 0) = 0) : U = V := by
  let B (Y : Word m) := fun w => if w = v then Y else A w
  have mem (Y) (hy : Y ∈ S v) : accepts S (B Y) := by
    intro w
    by_cases h : w = v
    · simpa [B,h] using hy
    simpa [B,h] using base w
  have eq : eval (B U) G = eval (B V) G := by
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : w = v
    · simpa [B,h] using tie
    simp [B,h]
  suffices B U = B V by simpa [B] using congrFun this v
  refine reg.equal_of_fixed (mem U hu) (mem V hv) eq ?_ ?_
  · rintro ⟨w,i⟩ h
    by_cases e : w = v
    · subst w
      simpa [B] using fixed i h
    simp [B,e]
  intro g hg he
  refine Eq.trans ?_ (sum g hg he)
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : p.1 = v <;> simp [change,B,h]

end Layout.FreeRegular

namespace Position.PaidPath

variable {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} (path : X.PaidPath Y) (base : X.L.groups = ∅)
include path base

theorem equal_of_balanced
    (hu : accepts Y.S U) (hv : accepts Y.S V) (tie : eval U Y.G = eval V Y.G)
    (wire : ∀ p, change U V p = change U V (Y.L.wire p)) : U = V :=
  (path.freeRegular base).equal_of_balanced hu hv tie wire (fun _ hg he => (he hg).elim)

theorem local_unique {v : Fin n} {U V : Word m}
    (hu : U ∈ Y.S v) (hv : V ∈ Y.S v) (tie : Y.G v U = Y.G v V)
    (fixed : ∀ i, Y.L.wire (v,i) ≠ (v,i) → U i = V i) : U = V :=
  (path.freeRegular base).local_unique (A := Y.A) (fun w => (Y.now.peak w).1)
    hu hv tie fixed (fun _ hg he => (he hg).elim)

end Position.PaidPath
end TriangleFree.Search
