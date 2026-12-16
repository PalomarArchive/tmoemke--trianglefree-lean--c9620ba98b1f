-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetBlocksBase

@[expose] public section

/-!
Two queried endpoints reveal every triangle through an edge. In a triangle
every edge has at least one of these endpoints. Thus testing for absence
requires no information about stars beyond the queried pair.
-/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
variable {n m : ℕ} (G : Graph n m) {M : Word m} {B : DoubleWord n m}
    {s : Finset (Fin n × Star m)}

def newSingle (M : Word m) (s : Finset (Fin n × Star m)) (a : Star m) (i : Fin m) : Prop :=
  M i = false ∧ i ∈ a.1.val ∧ G.innerEdge s i ∧
  ¬∃ A, Tri (G.unionAdj M (reported s)) A ∧ (G.edge i).1 ∈ A ∧ (G.edge i).2 ∈ A

def squareOK (M : Word m) (s : Finset (Fin n × Star m)) : Prop :=
  ∀ x a, (x,a) ∈ s → ∀ i j, i ≠ j → G.newSingle M s a i → G.newSingle M s a j →
    G.readSign (G.double M) x a false (Fin.castAdd 2 j) =
    -G.readSign (G.double M) x a false (Fin.castAdd 2 i)

theorem triangle_reported (hb : G.DoubleFeasible B) (tags : Fin n → Fin 8 → Fin 3)
    (r : Query.Reports (G.encodeStar hb tags) s) {i : Fin m} (full : G.innerEdge s i)
    {A : Finset (Fin n)} (t : Tri (G.unionAdj M (first B)) A)
    (l : (G.edge i).1 ∈ A) (u : (G.edge i).2 ∈ A) : Tri (G.unionAdj M (reported s)) A := by
  have one : ((A.erase (G.edge i).1).erase (G.edge i).2).card ≤ 1 := by
    have right : (G.edge i).2 ∈ A.erase (G.edge i).1 :=
      mem_erase.mpr ⟨(G.ordered i).ne.symm,u⟩
    rw [card_erase_of_mem right,card_erase_of_mem l,t.1]
  have unseen {x : Fin n} (hx : x ∈ A) (h : ¬innerQuery s x) :
      x ∈ (A.erase (G.edge i).1).erase (G.edge i).2 :=
    mem_erase.mpr ⟨fun e => h (e.symm ▸ full.2),mem_erase.mpr ⟨fun e => h (e.symm ▸ full.1),hx⟩⟩
  refine ⟨t.1,?_⟩
  intro x hx y hy d
  have edge := t.sub hx hy d
  rw [G.innerView_reported hb tags r]
  by_cases qx : innerQuery s x
  · rw [unionAdj,G.inner_paint _ x qx y]
    exact edge
  have qy : innerQuery s y := by
    by_contra hn
    exact d (card_le_one_iff.mp one (unseen hx qx) (unseen hy hn))
  rw [unionAdj,G.paint_symm _ x y,G.paint_symm (G.innerView s (first B)) x y,G.inner_paint _ y qy x]
  exact t.sub hy hx d.symm

theorem single_net {C : Type*} [DecidableEq C] (π : DLink n m → C)
    (z : Signals n m) (x : DSite n) (i : Fin (m+2))
    (single : ∀ e, π e = π (linkAt x.1 x.2 i) → e = linkAt x.1 x.2 i) :
    componentNet π z (π (linkAt x.1 x.2 i)) x = z x.1 x.2 i := by
  have mem : i ∈ univ.filter (fun j => π (linkAt x.1 x.2 j) = π (linkAt x.1 x.2 i)) :=
    mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [componentNet,sum_eq_single_of_mem _ mem]
  exact fun j hj ne => (ne (linkAt_injective x.1 x.2 (single _ (mem_filter.mp hj).2))).elim

end TriangleFree.Graph
