-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ScenarioDoubleBase

@[expose] public section

/-! Any feasible split projecting to M in the first copy must use M
in the second copy as well. The nested slack assignment then fixes the
entire doubled word. -/
namespace TriangleFree.Graph
open DoubleWord
variable {n m : ℕ} (G : Graph n m)

theorem targeted_left {M N : Word m} {same : Bool} (hm : G.Feasible M)
    (hi : Indecomposable G.family M N) (eq : same = true ↔ G.degree M = G.degree N)
    {C D : DoubleWord n m} (hc : G.DoubleFeasible C) (hd : G.DoubleFeasible D)
    (sp : Split (G.double M) (G.targeted M N same) C D) (fst : first C = M) :
    C = G.double M := by
  have two := ((split_iff _ _ _ _).mp sp).2.1
  rw [second_double,second_targeted] at two
  have snd : second C = M := by
    by_cases h : same = true
    · rw [ite_eq_left h] at two
      funext i
      specialize two i
      cases a : M i <;> cases b : second C i <;> cases c : second D i <;>
        first | rfl | norm_num [bit,a,b,c] at two
    rw [ite_eq_right h] at two
    rcases hi _ ((G.mem_family _).mpr hc.right) _ ((G.mem_family _).mpr hd.right) two with u|u
    · exact u
    have rev : Split M N (second D) (second C) := fun i =>
      (two i).trans (add_comm _ _)
    have cn := rev.after_left u
    have deg := hc.degrees
    rw [fst,cn] at deg
    exact (h (eq.mpr deg)).elim
  obtain ⟨a,b⟩ := G.targeted_slacks hm hc sp fst
  calc
    C = pack (first C) (second C) (slack₀ C) (slack₁ C) := (pack_parts C).symm
    _ = G.double M := by simp only [fst,snd,a,b,double,slack₀_pack,slack₁_pack]

theorem targeted_lift {M N : Word m} (hm : G.Feasible M) (hn : G.Feasible N)
    (hi : Indecomposable G.family M N) (same : Bool)
    (eq : same = true ↔ G.degree M = G.degree N) :
    G.DoubleFeasible (G.targeted M N same) ∧
    Indecomposable G.doubleFamily (G.double M) (G.targeted M N same) := by
  refine ⟨G.targeted_feasible hm hn same eq,?_⟩
  intro C hc D hd sp
  rw [mem_doubleFamily] at hc hd
  have one := ((split_iff _ _ _ _).mp sp).1
  rw [first_double,first_targeted] at one
  rcases hi _ ((G.mem_family _).mpr hc.left) _ ((G.mem_family _).mpr hd.left) one with c|d
  · exact Or.inl (G.targeted_left hm hi eq hc hd sp c)
  · exact Or.inr (G.targeted_left hm hi eq hd hc (fun i => (sp i).trans (add_comm _ _)) d)

end TriangleFree.Graph
