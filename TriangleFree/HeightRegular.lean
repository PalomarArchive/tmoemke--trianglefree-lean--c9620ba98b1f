-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BalancedLift
public import TriangleFree.DoubleRectify

@[expose] public section

/-!
For a block of contractions at one height the balance equations of the
new centers may all be dropped at once. A variation may have an odd
total on the newest center, so first correct twice the variation.
Evenness before contraction forces the doubled defect to be divisible
by four. This makes the original total even and permits a second,
integral correction of the undoubled variation.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual TriangleFree.CycleOdd

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ}
    {L : Layout (Port n m)} {E : Finset (Finset (Port n m))}

def FreeRegular (L : Layout (Port n m)) (S : Domain n m) (G : Table n m ℝ)
    (E : Finset (Finset (Port n m))) :=
  ∀ x, Changes S G x 0 → (∀ p, x p = x (L.wire p)) →
    (∀ g ∈ L.groups, g ∉ E → ∑ p ∈ g, x p = 0) → ∀ p, Even (x p)

theorem Regular.free (reg : L.Regular S G) : L.FreeRegular S G ∅ :=
  fun x hx wire sum => reg x hx ⟨wire,fun g hg => sum g hg (Finset.notMem_empty _)⟩

theorem FreeRegular.regular (reg : L.FreeRegular S G E) : L.Regular S G :=
  fun x hx bal => reg x hx bal.1 fun g hg _ => bal.2 g hg

theorem FreeRegular.mono {F : Finset (Finset (Port n m))} (reg : L.FreeRegular S G E)
    (sub : ∀ g ∈ L.groups, g ∈ F → g ∈ E) : L.FreeRegular S G F :=
  fun x hx wire sum => reg x hx wire fun g hg he => sum g hg (mt (sub g hg) he)

private def PartialChange (L : Layout (Port n m)) (S : Domain n m) (G : Table n m ℝ)
    (E : Finset (Finset (Port n m))) (z : Port n m ⊕ Port n m → ℤ) :=
  Changes S G (fun p => z (.inl p)) 0 ∧
  (∀ g ∈ L.groups, g ∉ E → ∑ p ∈ g, z (.inr p) = 0) ∧
  ∀ p, ¬L.marked p → z (.inr p) = 0

private theorem PartialChange.double {x} (hx : L.PartialChange S G E x) :
    L.PartialChange S G E (x+x) := by
  refine ⟨neutral_add _ _ hx.1 hx.1,fun g hg he => ?_,fun p hp => ?_⟩
  · simp only [Pi.add_apply,Finset.sum_add_distrib,hx.2.1 g hg he,add_zero]
  simp only [Pi.add_apply,hx.2.2 p hp,add_zero]

private theorem PartialChange.correct {x z} (hx : L.PartialChange S G E x)
    (corr : L.Whole (neutral S G) (z-x)) : L.PartialChange S G E z := by
  refine ⟨?_,fun g hg he => ?_,fun p hp => ?_⟩
  · have h := neutral_add _ _ corr.1 hx.1
    simpa only [neutral,Pi.add_def,Pi.sub_apply,sub_add_cancel] using h
  · have h := corr.2.1 g hg
    simpa only [Pi.sub_apply,Finset.sum_sub_distrib,hx.2.1 g hg he,sub_zero] using h
  simpa only [Pi.sub_apply,hx.2.2 p hp,sub_zero] using corr.2.2 p hp

private theorem PartialChange.even {z} (hz : L.PartialChange S G E z)
    (reg : L.FreeRegular S G E) (bal : ∀ p, z p = z (L.mate p)) : ∀ p, Even (z p) := by
  have pair (p : Port n m) (h : L.marked p) : z (.inl p) = z (.inr p) := by
    simpa [mate,h] using bal (.inl p)
  have he : ∀ p : Port n m, Even (z (.inl p)) := by
    apply reg _ hz.1
    · intro p
      by_cases h : L.marked p
      · rw [L.marked_fixed h]
      simpa [mate,h] using bal (.inl p)
    intro g hg he
    exact (Finset.sum_congr rfl fun p hp => pair p ⟨g,hg,hp⟩).trans (hz.2.1 g hg he)
  rintro (p | p)
  · exact he p
  by_cases h : L.marked p
  · rw [← pair p h]
    exact he p
  rw [hz.2.2 p h]
  exact Even.zero

namespace Round

variable (T : L.Round k) {A : Assignment n m} {c : Port n m → Bool}

theorem correct_free (last : T.Last (directions A c)) (cert : T.Certified A S G c)
    (reg : L.FreeRegular S G E) (x : Port n m ⊕ Port n m → ℤ) (M : Fin k → ℤ)
    (real : Changes S G (fun p => x (.inl p)) 0)
    (sum : ∀ g ∈ L.groups, g ∉ E → ∑ p ∈ g, x (.inr p) = 0)
    (unused : ∀ p, ¬L.marked p → x (.inr p) = 0)
    (off : ∀ p, T.off p → x p = x (L.mate p))
    (parity : ∀ i, Even (x (T.C.left i) - x (T.C.right i) - M i)) :
    ∃ z : Port n m ⊕ Port n m → ℤ, (∀ p, Even (z p)) ∧ (∀ p, T.off p → z p = x p) ∧
      (∀ i, Even (z (T.C.left i) - z (T.C.right i) - M i)) := by
  have hx : L.PartialChange S G E x := ⟨real,sum,unused⟩
  have total : Even (∑ i, M i) := by
    obtain ⟨z,corr,bal,_,_,four⟩ := T.C.rectify_even (directions A c) L.mate_inv last
      (x+x) (M+M) (L.Whole (neutral S G))
      (L.whole_add neutral_add) (L.whole_scale neutral_scale)
      ⟨Changes.zero,by simp [Centered]⟩ cert
      (fun p hp => by simp only [Pi.add_apply,off p hp])
      (fun i => by
        simp only [Pi.add_apply,add_sub_add_comm]
        exact ⟨_,rfl⟩)
      (by simp only [Pi.add_apply,Finset.sum_add_distrib]; exact ⟨_,rfl⟩)
    exact T.C.double_defect (directions A c) parity (four ((hx.double.correct corr).even reg bal))
  obtain ⟨z,corr,bal,ext,even,_⟩ := T.C.rectify_even (directions A c) L.mate_inv last
    x M (L.Whole (neutral S G)) (L.whole_add neutral_add) (L.whole_scale neutral_scale)
    ⟨Changes.zero,by simp [Centered]⟩ cert off parity total
  exact ⟨z,(hx.correct corr).even reg bal,ext,even⟩

end Round
end TriangleFree.Search.Layout
