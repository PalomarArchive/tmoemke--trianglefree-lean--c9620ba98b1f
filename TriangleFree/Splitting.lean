-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Push
public import TriangleFree.Recovery
public import TriangleFree.Support

@[expose] public section

/-! No facial theory is needed for the forward inclusion. A nontrivial
splitting partitions the support of the difference from a fixed word. -/
namespace TriangleFree
variable {d m : ℕ}

def Split (A B C D : Word d) : Prop :=
  ∀ i, bit (A i) + bit (B i) = bit (C i) + bit (D i)

def Indecomposable (S : Finset (Word d)) (A B : Word d) : Prop :=
  ∀ C ∈ S, ∀ D ∈ S, Split A B C D → C = A ∨ D = A

theorem split_diff {A B C D : Word d} (h : Split A B C D) :
    diff A B = diff A C + diff A D := by
  funext i
  simp only [Pi.add_apply, diff]
  linarith [h i]

theorem split_dist {A B C D : Word d} (h : Split A B C D) :
    dist A B = dist A C + dist A D := by
  have hq : (dist A B : ℚ) = (dist A C : ℚ) + (dist A D : ℚ) := by
    rw [← mass_diff, ← mass_diff, ← mass_diff, split_diff h]
    simp [dot, mul_add, Finset.sum_add_distrib]
  exact_mod_cast hq

theorem split_induction {S : Finset (Word d)} (A : Word d) (P : Vec d → Prop)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u + v))
    (base : ∀ B ∈ S, B ≠ A → Indecomposable S A B → P (diff A B))
    (B : Word d) (hB : B ∈ S) : P (diff A B) := by
  induction B using (measure (dist A)).wf.induction with
  | h B ih =>
    by_cases eq : B = A
    · subst B
      simpa [show diff A A = 0 by funext i; simp [diff]] using zero
    by_cases done : Indecomposable S A B
    · exact base B hB eq done
    unfold Indecomposable at done
    push Not at done
    obtain ⟨C, hc, D, hd, sp, nc, nd⟩ := done
    have hc' : dist A C ≠ 0 := mt (dist_zero_iff A C).mp (Ne.symm nc)
    have hd' : dist A D ≠ 0 := mt (dist_zero_iff A D).mp (Ne.symm nd)
    have he := split_dist sp
    rw [split_diff sp]
    exact add _ _ (ih C (show dist A C < dist A B by omega) hc)
                  (ih D (show dist A D < dist A B by omega) hd)

/-- Only closure properties of the projection of a homogeneous LP. -/
structure ClosedCone (K : Vec m → Prop) : Prop where
  zero : K 0
  add : ∀ u v, K u → K v → K (u + v)
  scale : ∀ (c : ℚ) (u : Vec m), 0 ≤ c → K u → K (c • u)

theorem ClosedCone.mix_mem {S : Finset (Word m)} {M : Word m} {K : Vec m → Prop}
    (hK : ClosedCone K) (h : ∀ N ∈ S, K (diff M N)) {y : Vec m} (hy : InCone S M y) :
    K y := by
  obtain ⟨t, ht, rfl⟩ := hy
  have eq : mix S M t = ∑ N ∈ S, t N • diff M N := by
    funext i
    simp [mix, Finset.sum_apply]
  rw [eq]
  exact Finset.sum_induction _ K hK.add hK.zero (fun N hN => hK.scale _ _ (ht N hN) (h N hN))

/-- The extension is arbitrary. Only the incumbent lift has to stay fixed. -/
theorem forward {S : Finset (Word m)} {M : Word m} {K : Vec m → Prop}
    (hK : ClosedCone K) (T : Finset (Word d)) (A : Word d) (π : Fin m → Fin d)
    (atM : A ∘ π = M) (extend : ∀ N ∈ S, ∃ B ∈ T, B ∘ π = N)
    (localProof : ∀ B ∈ T, B ≠ A → Indecomposable T A B → K (diff M (B ∘ π)))
    {y : Vec m} (hy : InCone S M y) : K y := by
  subst M
  refine hK.mix_mem (S := S) (M := A ∘ π) ?_ hy
  intro N hN
  obtain ⟨B,hB,rfl⟩ := extend N hN
  exact split_induction A (fun z => K (z ∘ π)) hK.zero
    (fun u v hu hv => hK.add (u ∘ π) (v ∘ π) hu hv) localProof B hB

end TriangleFree
