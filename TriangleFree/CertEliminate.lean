-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Separation
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
Rational feasibility with arbitrary finite coordinate names. Transport
the row invariant along a bijection, then pull the solution of the
numbered system back through that same bijection.
-/
namespace TriangleFree.Separation

theorem finite_feasible {ι : Type} [Fintype ι] (P : (ι → ℚ) → ℚ → Prop)
    (base : ∀ c d, P c d → c = 0 → 0 ≤ d)
    (closed : ∀ c d e f a b, P c d → P e f → 0 ≤ a → 0 ≤ b →
      P (fun j => a*c j + b*e j) (a*d + b*f))
    (S : Finset ((ι → ℚ) × ℚ)) (ok : ∀ z ∈ S, P z.1 z.2) :
    ∃ w : ι → ℚ, ∀ z ∈ S, (∑ j, w j * z.1 j) ≤ z.2 := by
  classical
  let e := Fintype.equivFin ι
  let numbered (z : (ι → ℚ) × ℚ) : Row (Fintype.card ι) := (fun j => z.1 (e.symm j), z.2)
  let valid (z : Row (Fintype.card ι)) := P (fun i => z.1 (e i)) z.2
  have zero (z) (hz : valid z) (eq : z.1 = 0) : 0 ≤ z.2 :=
    base _ _ hz (by rw [eq]; rfl)
  have keep (i z t) (hz : valid z) (ht : valid t) (neg : z.1 i < 0) (pos : 0 < t.1 i) :
      valid (cancel i z t) :=
    closed _ _ _ _ (t.1 i) (-z.1 i) hz ht pos.le (neg_nonneg.mpr neg.le)
  have init (z) (hz : z ∈ S.image numbered) :
      valid z ∧ ∀ j ∉ Finset.univ, z.1 j = 0 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨?_,by simp⟩
    simpa [valid,numbered] using ok t ht
  obtain ⟨w,hw⟩ := feasible valid zero keep Finset.univ (S.image numbered) init
  refine ⟨fun i => w (e i),fun z hz => ?_⟩
  have eq : (∑ i, w (e i) * z.1 i) = dot w (numbered z).1 :=
    Fintype.sum_equiv e _ _ fun i => by simp [numbered]
  exact eq.trans_le (hw _ (Finset.mem_image_of_mem _ hz))

end TriangleFree.Separation
