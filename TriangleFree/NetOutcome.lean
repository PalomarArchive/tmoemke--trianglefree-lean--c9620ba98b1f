-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarSystem

@[expose] public section

/-! Any completed exploration under the actual system has either no
nonzero nets or exactly one positive and one negative net. This is a
statement about a local law, with no global sample space assumption. -/
namespace TriangleFree.Graph
open Visible Query Finset
open scoped Classical

variable {n m k : ℕ} (G : Graph n m) {M : Word m} {s : Finset (Fin n × Star m)}
    {A : Finset (Fin n)}

def Oriented (M : Word m) (A : Finset (Fin n)) (s : Finset (Fin n × Star m)) : Prop :=
  let R := G.unionAdj M (reported s)
  let S := component R A
  let T := oddVerts (G.paint M) (G.paint (reported s)) (Link R A) S
  ∀ f : Fin n → Star m, (∀ v ∈ S, (v,f v) ∈ s) →
    let z := fun x => G.reportNet M R A x (f x)
    (∀ x ∈ S, x ∉ T → z x = 0) ∧
    (T = ∅ ∨ ∃ u v, u ≠ v ∧ T = {u,v} ∧ z u = 1 ∧ z v = -1)

theorem oriented_of_screen (h : G.Screen M s) (t : Tri (G.unionAdj M (reported s)) A) :
    G.Oriented M A s := by
  let R := G.unionAdj M (reported s)
  let S := component R A
  let T := oddVerts (G.paint M) (G.paint (reported s)) (Link R A) S
  intro f agree
  let z := fun x => G.reportNet M R A x (f x)
  have closed (x) (hx : x ∈ S) : innerQuery s x := ⟨_,agree x hx⟩
  have within : T ⊆ S := filter_subset _ _
  have small : T.card ≤ 2 := h.paired A t closed
  have active (x) (hx : x ∈ T) : z x = 1 ∨ z x = -1 :=
    (h.nets A t closed x (within hx) _ (agree x (within hx))).1
      (Nat.odd_iff.mpr (mem_filter.mp hx).2)
  have off (x) (hx : x ∈ S) (no : x ∉ T) : z x = 0 :=
    (h.nets A t closed x hx _ (agree x hx)).2
      (fun p => no (mem_filter.mpr ⟨hx,Nat.odd_iff.mp p⟩))
  have bal : ∑ x ∈ T, z x = 0 := (sum_subset within off).trans (h.zero A t f agree)
  refine ⟨off,?_⟩
  rcases eq_empty_or_nonempty T with eq | pos
  · exact Or.inl eq
  right
  have two : T.card = 2 := by
    have := card_pos.mpr pos
    by_contra ne
    obtain ⟨x,eq⟩ := card_eq_one.mp (show T.card = 1 by omega)
    have act := active x (by rw [eq]; exact mem_singleton_self _)
    rw [eq,sum_singleton] at bal
    omega
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
  have act := active u (by simp [eq])
  rw [eq,sum_pair ne] at bal
  rcases act with e|e
  · exact ⟨u,v,ne,eq,e,show z v = -1 by omega⟩
  · exact ⟨v,u,ne.symm,eq.trans (pair_comm _ _),show z v = 1 by omega,e⟩

theorem system_explore {P : Law (Fin n) (Star m) k} (hm : G.Feasible M)
    (sound : Sound (G.starSpec (G.Screen M)) P) (pos : 0 < P.mass s)
    (budget : s.card + 57 < k) (t : Tri (G.unionAdj M (reported s)) A) :
    ∃ u, s ⊆ u ∧ u.card ≤ s.card + 57 ∧ 0 < P.mass u ∧
      Tri (G.unionAdj M (reported u)) A ∧
      (∀ v ∈ component (G.unionAdj M (reported u)) A, innerQuery u v) ∧ G.Oriented M A u := by
  obtain ⟨u,sub,time,p,tri,done⟩ := G.explore_positive hm sound (fun _ h => h.short) pos budget t
  exact ⟨u,sub,time,p,tri,done,G.oriented_of_screen (sound _ (time.trans budget.le) p).2 tri⟩

end TriangleFree.Graph
