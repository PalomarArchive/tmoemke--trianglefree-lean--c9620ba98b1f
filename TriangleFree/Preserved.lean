-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Frame

@[expose] public section

/-!
The live ordinary wires keep both their original identities and their
bit readings through every projection. Their skew prices can therefore
be charged directly on the original words.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {L : Layout (Port n m)} {f : MapAt n m}

def Preserved (W : Wires n m) (L : Layout (Port n m)) (f : MapAt n m) :=
  ∀ p : Port n m, L.wire p ≠ p → W.rev p = L.wire p ∧ ∀ X, f p.1 X p.2 = X p.2

theorem Round.preserved_next (T : L.Round k) (pos : 0 < k) (A : Assignment n m)
    (orig : Preserved W L f) : Preserved W (T.next pos) (T.mapped A f) := by
  intro p h
  change T.wire p ≠ p at h
  have off : T.away p := by
    by_contra no
    exact h (by rw [wire,ite_eq_right no])
  have wire_eq : (T.next pos).wire p = L.wire p := ite_eq_left off
  obtain ⟨eq,bits⟩ := orig p (by rw [← wire_eq]; exact h)
  refine ⟨eq.trans wire_eq.symm,fun X => ?_⟩
  exact (T.project_outside A (fun _ => f p.1 X) p off).trans (bits X)

theorem Preserved.skew (orig : Preserved W L f) {σ : Port n m → ℝ}
    (anti : ∀ a, σ (L.wire a) = -σ a) : ∀ a, σ (W.rev a) = -σ a := by
  intro a
  by_cases h : L.wire a = a
  · have m : L.wire (W.rev a) = W.rev a := by
      by_contra ne
      have eq := (orig _ ne).1
      rw [W.inv] at eq
      have same : a = W.rev a := L.inv.injective (h.trans eq)
      exact ne (eq.symm.trans same)
    have ha := anti a
    have hm := anti (W.rev a)
    rw [h] at ha
    rw [m] at hm
    linarith
  rw [(orig a h).1,anti]

theorem Preserved.ordinary (orig : Preserved W L f) {σ : Port n m → ℝ}
    (anti : ∀ a, σ (L.wire a) = -σ a) (v) (X) :
    priceScore σ v (f v X) = priceScore σ v X := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : L.wire (v,i) = (v,i)
  · have eq := anti (v,i)
    rw [h] at eq
    rw [show σ (v,i) = 0 by linarith,zero_mul,zero_mul]
  have e : f v X i = X i := (orig _ h).2 X
  rw [e]

end TriangleFree.Search.Layout
