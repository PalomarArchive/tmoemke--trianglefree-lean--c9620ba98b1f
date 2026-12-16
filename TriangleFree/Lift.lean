-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Graph
public import TriangleFree.Splitting

@[expose] public section

/-! A homogeneous rational system with unrestricted auxiliary variables.
We add the elementary tight rows explicitly, so the extension proof never
has to establish them for arbitrary lifted points. -/
namespace TriangleFree
variable {n m d r : ℕ}

structure Lift (m d r : ℕ) where
  edgeRow : Fin r → Vec m
  auxRow : Fin r → Vec d

namespace Lift

def Holds (L : Lift m d r) (y : Vec m) (z : Vec d) : Prop :=
  ∀ i, dot (L.edgeRow i) y + dot (L.auxRow i) z ≤ 0

def Projects (L : Lift m d r) (y : Vec m) : Prop := ∃ z, L.Holds y z

theorem closed (L : Lift m d r) : ClosedCone L.Projects where
  zero := ⟨0, by intro i; simp [dot]⟩
  add := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun i => ?_⟩
    have plus {k : ℕ} (x u v : Vec k) : dot x (u + v) = dot x u + dot x v := by
      simp [dot, mul_add, Finset.sum_add_distrib]
    rw [plus, plus]
    linarith [ha i, hb i]
  scale := by
    rintro c u hc ⟨a, ha⟩
    refine ⟨c • a, fun i => ?_⟩
    have mul {k : ℕ} (x u : Vec k) : dot x (c • u) = c * dot x u := by
      simp [dot, Finset.mul_sum, mul_left_comm]
    rw [mul, mul, ← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos hc (ha i)

/-- A sufficient primal condition. T may be a doubled graph family. -/
def Extends (L : Lift m d r) (S : Finset (Word m)) (M : Word m) : Prop :=
  ∃ (k : ℕ) (T : Finset (Word k)) (A : Word k) (π : Fin m → Fin k),
    A ∈ T ∧ A ∘ π = M ∧ (∀ N ∈ S, ∃ B ∈ T, B ∘ π = N) ∧
    ∀ B ∈ T, B ≠ A → Indecomposable T A B → L.Projects (diff M (B ∘ π))

theorem extends_cone {L : Lift m d r} {S : Finset (Word m)} {M : Word m}
    (h : L.Extends S M) {y : Vec m} (hy : InCone S M y) : L.Projects y := by
  obtain ⟨_, T, A, π, _, hm, extend, base⟩ := h
  exact forward L.closed T A π hm extend base hy

end Lift

namespace Graph

variable (G : Graph n m)

theorem local_cone (M : Word m) : ClosedCone (G.Local M) where
  zero := by simp [Local, dot]
  add := by
    intro u v hu hv
    refine ⟨fun i hi => add_nonneg (hu.1 i hi) (hv.1 i hi), fun x hx => ?_⟩
    simpa [dot, mul_add, Finset.sum_add_distrib] using add_nonpos (hu.2 x hx) (hv.2 x hx)
  scale := by
    intro c u hc hu
    refine ⟨fun i hi => mul_nonneg hc (hu.1 i hi), fun x hx => ?_⟩
    simpa [dot, Finset.mul_sum, mul_left_comm] using
      mul_nonpos_of_nonneg_of_nonpos hc (hu.2 x hx)

theorem local_of_diff (M N : Word m) (hN : N ∈ G.family) : G.Local M (diff M N) := by
  constructor
  · intro i hi
    cases hn : N i <;> simp [diff, hi, hn, bit]
  · intro v hv
    rw [dot_diff, sub_nonpos]
    exact (((G.mem_family N).mp hN).1 v).trans hv.ge

def cone (M : Word m) (L : Lift m d r) (y : Vec m) : Prop :=
  G.Local M y ∧ L.Projects y

theorem cone_forward {M : Word m} {L : Lift m d r} (h : L.Extends G.family M)
    (y : Vec m) (hy : InCone G.family M y) : G.cone M L y :=
  ⟨(G.local_cone M).mix_mem (G.local_of_diff M) hy, Lift.extends_cone h hy⟩

/-- Two remaining geometric obligations at an incumbent. The second is
only for nonnegative objectives with the two coverage properties. -/
structure Conditions (M : Word m) (L : Lift m d r) : Prop where
  extend : L.Extends G.family M
  compare : ∀ w, Best G.family w M → G.Covered M w → (∀ i, 0 ≤ w i) →
    ∀ y, G.cone M L y → dot w y ≤ 0

end Graph
end TriangleFree
