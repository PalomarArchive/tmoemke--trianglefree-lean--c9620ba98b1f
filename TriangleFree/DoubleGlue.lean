-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleAttach

@[expose] public section

/-! A common finite law for all bags of a layout, including all their
subsets. No assertion is made for subsets crossing several bags. -/
namespace TriangleFree.Query
open Finset
open scoped Classical
variable {V A Ω : Type} [DecidableEq V] [DecidableEq A] [Fintype A] [Fintype Ω]
    {k : ℕ} {P : Law V A k} {q : Ω → ℚ} {Y : Ω → V → A}

theorem Layout.realize {bags : Finset V → Prop} (L : Layout V k bags)
    (P : Law V A k) (fallback : A) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℚ) (Y : Ω → V → A),
      (∀ o, 0 ≤ q o) ∧ (∀ B, bags B → Realizes P q Y B) := by
  induction L with
  | start =>
    refine ⟨Unit,inferInstance,fun _ => 1, fun _ _ => fallback,fun _ => zero_le_one,?_⟩
    rintro B rfl f
    simp [marg, SameOn, stamp, P.unit]
  | attach prev v B fresh sep size ih =>
    obtain ⟨U,inst,p,X,nn,real⟩ := ih
    obtain ⟨C,c,sub⟩ := sep
    have rb := (real C c).restrict (prev.small C c) sub
    have hv : v ∉ B := fun h => fresh C c (sub h)
    refine ⟨U × A,inferInstance,multiplied P fallback B v p X,updated X v,
      fun x => mul_nonneg (nn x.1) (P.kernel_nonneg fallback v size _ _),?_⟩
    rintro D (old|rfl)
    · exact (real D old).keep fallback size (fresh D old)
    · exact rb.add_bag fallback size hv

theorem Realizes.unit (h : Realizes P q Y ∅) (fallback : A) : (∑ o, q o) = 1 := by
  simpa [marg, SameOn, stamp, P.unit] using h (fun _ => fallback)

theorem Realizes.positive {B : Finset V} (h : Realizes P q Y B)
    (nn : ∀ o, 0 ≤ q o) {o : Ω} (pos : 0 < q o) : 0 < P.mass (stamp B (Y o)) := by
  rw [← h (Y o), marg]
  refine sum_pos' (fun i _ => ?_) ⟨o,mem_univ _,?_⟩
  · split
    · exact nn i
    · exact le_rfl
  · simpa [SameOn] using pos

theorem Realizes.singleton {v : V} (h : Realizes P q Y {v}) (a : A) :
    (∑ o, if Y o v = a then q o else 0) = P.mass {(v,a)} := by
  have eq : stamp {v} (fun _ => a) = {(v,a)} := by
    rw [stamp,map_singleton]
    rfl
  simpa [marg, SameOn, eq]
    using h (fun _ => a)

end TriangleFree.Query
