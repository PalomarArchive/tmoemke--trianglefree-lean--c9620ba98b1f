-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarScreen
public import TriangleFree.DoubleRigid
public import TriangleFree.SignReplay

@[expose] public section

/-! Each copy inherits degree-preserving rigidity. Singleton and empty
fibres of the component map have at most two odd sites. -/
namespace TriangleFree.Graph
open DoubleWord Finset
variable {n m : ℕ} (G : Graph n m)

theorem DoubleFeasible.replace_second {G : Graph n m} {A : DoubleWord n m}
    (a : G.DoubleFeasible A) {U : Word m} (hu : G.Feasible U)
    (du : G.degree U = G.degree (second A)) :
    G.DoubleFeasible (pack (first A) U (slack₀ A) (slack₁ A)) := by
  constructor
  · simpa only [first_pack] using a.left
  · simpa only [second_pack] using hu
  · simpa only [first_pack, slack, slack₀_pack, slack₁_pack] using a.tightLeft
  · simpa only [second_pack, du, slack, slack₀_pack, slack₁_pack] using a.tightRight

theorem side_rigid {A B : DoubleWord n m} (a : G.DoubleFeasible A) (b : G.DoubleFeasible B)
    (hi : Indecomposable G.doubleFamily A B) (c : Bool) : G.Rigid (side A c) (side B c) := by
  cases c
  · exact G.rigid_of_double a b hi
  change G.Rigid (second A) (second B)
  intro U V hu hv sp du dv
  have hc := (G.mem_doubleFamily _).mpr (a.replace_second hu du)
  have hd := (G.mem_doubleFamily _).mpr (b.replace_second hv dv)
  have split : Split A B (pack (first A) U (slack₀ A) (slack₁ A))
      (pack (first B) V (slack₀ B) (slack₁ B)) := by
    rw [split_iff]
    simp only [first_pack, second_pack, slack₀_pack, slack₁_pack]
    exact ⟨fun _ => rfl, sp, fun _ => rfl, fun _ => rfl⟩
  rcases hi _ hc _ hd split with eq | eq
  · exact Or.inl (by simpa only [second_pack] using congrArg second eq)
  · exact Or.inr (by simpa only [second_pack] using congrArg second eq)

theorem side_feasible {A : DoubleWord n m} (a : G.DoubleFeasible A) (c : Bool) :
    G.Feasible (side A c) := by
  cases c
  · exact a.left
  · exact a.right

variable (M N : DoubleWord n m) (π : DLink n m → Finset (DLink n m))

theorem single_small (e : DLink n m) (h : ∀ f, π f = π e → f = e) :
    (univ.filter fun x => Odd (G.componentDegree M N π (π e) x)).card ≤ 2 := by
  have bound : ({(G.ends e).1,(G.ends e).2} : Finset _).card ≤ 2 := by
    rw [card_insert_of_notMem (by simpa using G.ends_ne e),card_singleton]
  apply le_trans _ bound
  apply card_le_card
  intro x hx
  by_contra hn
  simp only [mem_insert, mem_singleton, not_or] at hn
  have eq : G.componentDegree M N π (π e) x = 0 := by
    refine sum_eq_zero fun f hf => ?_
    rw [h f (mem_filter.mp hf).2]
    exact G.ld_out M N e x hn.1 hn.2
  have odd := (mem_filter.mp hx).2
  rw [eq] at odd
  exact (by decide : ¬Odd (0 : ℕ)) odd

theorem empty_small (c : Finset (DLink n m)) (h : ¬∃ e, π e = c) :
    (univ.filter fun x => Odd (G.componentDegree M N π c x)).card ≤ 2 := by
  have eq (x : DSite n) : G.componentDegree M N π c x = 0 :=
    sum_eq_zero fun e he => (h ⟨e,(mem_filter.mp he).2⟩).elim
  simp [eq]

end TriangleFree.Graph
