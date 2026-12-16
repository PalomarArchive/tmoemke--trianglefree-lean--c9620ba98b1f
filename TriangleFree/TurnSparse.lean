-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnMinimal
public import TriangleFree.TurnCore
public import TriangleFree.TurnTip
public import TriangleFree.TurnDensity
public import TriangleFree.TurnFive
public import TriangleFree.TurnFour

@[expose] public section

/-! A sparse ambient triangle component admits a simultaneous choice of
opposite turns on every proper subfamily. In the five-vertex case the
density bound forces degree three at every vertex of the rim. -/
namespace TriangleFree.Turn
open Finset Graph.Visible
open scoped Classical
variable {α : Type} [DecidableEq α] [Fintype α] {R : α → α → Prop}
    {A : Finset α} {P : Paint α} {F : Family α}

theorem sparse_cover (sparse : let S := component R A; mass (Link R A) S S + 4 ≤ 4*S.card)
    (inside : ∀ B ∈ F, Reach R A B) (p : Proper P F) : Cover P F := by
  by_contra fail
  obtain ⟨D,s,bad⟩ := p.minimal fail
  have sub (B) (h : B ∈ D) := inside B (s h)
  have tip : ∀ ⦃x a b⦄, {x,a,b} ∈ D → (∀ y, Edge D x y → y=a ∨ y=b) → False :=
    fun _ _ _ => bad.no_tip
  have high := bad.high tip
  obtain ⟨x,N,eq,adj,lo,hi,_⟩ := turn_wheel sparse bad sub bad.connected high (bad.core tip)
  have nx : x ∉ N := fun hx => (adj x hx).1 rfl
  rcases (show N.card = 3 ∨ N.card = 4 by omega) with three|four
  · exact bad.four (by rw [eq,card_insert_of_notMem nx,three]) (fun y h => by
      rw [active_degree]; exact high y h)
  apply bad.five x N eq adj four
  let f (y : α) := ((insert x N).filter (Edge D y)).card
  have fx : 4 ≤ f x := by
    rw [← four]
    exact card_le_card fun y hy => mem_filter.mpr ⟨mem_insert_of_mem hy,adj y hy⟩
  have ge (j : α) (hj : j ∈ N) : 3 ≤ f j := by
    dsimp only [f]
    rw [← eq,active_degree]
    exact high j (by rw [eq]; exact mem_insert_of_mem hj)
  have bound := active_density sparse bad sub
  rw [eq,card_insert_of_notMem nx,four,mass,sum_insert nx] at bound
  change f x + (∑ j ∈ N, f j) + 4 ≤ 4*(4+1) at bound
  intro y hy
  have ey : f y = 3 := by
    by_contra ne
    have ll : ∑ j ∈ N, (3 + if j=y then 1 else 0 : ℕ) ≤ ∑ j ∈ N, f j := by
      apply sum_le_sum
      intro j hj
      have := ge j hj
      split
      · subst j; omega
      · omega
    rw [sum_add_distrib] at ll
    simp [four,hy] at ll
    omega
  have no : x ∉ N.filter (Edge D y) := fun h => nx (mem_filter.mp h).1
  dsimp only [f] at ey
  rw [filter_insert,ite_eq_left (adj y hy).symm,card_insert_of_notMem no] at ey
  omega

end TriangleFree.Turn
