-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleGraph
public import TriangleFree.VisibleBase

@[expose] public section

/-! A degree-preserving recoloring of either individual copy can be
performed without changing any edge outside that copy. -/
namespace TriangleFree.Graph

open DoubleWord
variable {n m : ℕ} (G : Graph n m)

theorem DoubleFeasible.replace_first {G : Graph n m} {A : DoubleWord n m}
    (ha : G.DoubleFeasible A) {U : Word m} (hu : G.Feasible U)
    (du : G.degree U = G.degree (first A)) :
    G.DoubleFeasible (pack U (second A) (slack₀ A) (slack₁ A)) := by
  constructor
  · simpa only [first_pack] using hu
  · simpa only [second_pack] using ha.right
  · simpa only [first_pack, du, slack, slack₀_pack, slack₁_pack] using ha.tightLeft
  · simpa only [second_pack, slack, slack₀_pack, slack₁_pack] using ha.tightRight

theorem rigid_of_double {A B : DoubleWord n m} (ha : G.DoubleFeasible A)
    (hb : G.DoubleFeasible B) (hi : Indecomposable G.doubleFamily A B) :
    G.Rigid (first A) (first B) := by
  intro U V hu hv sp du dv
  have hc := (G.mem_doubleFamily _).mpr (ha.replace_first hu du)
  have hd := (G.mem_doubleFamily _).mpr (hb.replace_first hv dv)
  have split : Split A B (pack U (second A) (slack₀ A) (slack₁ A))
      (pack V (second B) (slack₀ B) (slack₁ B)) := by
    rw [split_iff]
    simp only [first_pack, second_pack, slack₀_pack, slack₁_pack]
    exact ⟨sp, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rcases hi _ hc _ hd split with eq | eq
  · exact Or.inl (by simpa only [first_pack] using congrArg first eq)
  · exact Or.inr (by simpa only [first_pack] using congrArg first eq)

theorem rigid_of_indecomposable {M N : Word m} (hi : Indecomposable G.family M N) :
    G.Rigid M N :=
  fun U V hu hv sp _ _ => hi U ((G.mem_family _).mpr hu) V ((G.mem_family _).mpr hv) sp

end TriangleFree.Graph
