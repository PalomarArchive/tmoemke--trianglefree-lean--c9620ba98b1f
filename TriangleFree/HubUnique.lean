-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ArgumentPeel
public import TriangleFree.HubTheorem
public import TriangleFree.HubTraffic

@[expose] public section

/-! Paired arguments cannot occur in distinct pairs. Summing the hub
parities counts each active tree edge twice and each argument once. -/
namespace TriangleFree.Forest
open Finset Graph

theorem Pairing.ne {ι : Type} [DecidableEq ι] {A : Finset ι} {C : Finset (ι × ι)}
    (pairs : Pairing A C) {q : ι × ι} (hq : q ∈ C) : q.1 ≠ q.2 :=
  (pairs.ends hq).2.2

theorem Pairing.distinct {ι : Type} [DecidableEq ι] {A : Finset ι} {C : Finset (ι × ι)}
    (pairs : Pairing A C) {q r : ι × ι} (hq : q ∈ C) (hr : r ∈ C)
    (h : q.1 = r.1 ∨ q.1 = r.2 ∨ q.2 = r.1 ∨ q.2 = r.2) : q = r := by
  induction pairs with
  | empty => simp at hq
  | @more i j A C old _ hi hj ih =>
    rcases mem_insert.mp hq with rfl|hq <;> rcases mem_insert.mp hr with rfl|hr
    · rfl
    · obtain ⟨ha,hb,_⟩ := old.ends hr
      dsimp only at h
      rcases h with eq|eq|eq|eq
      · exact (hi (eq.symm ▸ ha)).elim
      · exact (hi (eq.symm ▸ hb)).elim
      · exact (hj (eq.symm ▸ ha)).elim
      · exact (hj (eq.symm ▸ hb)).elim
    · obtain ⟨ha,hb,_⟩ := old.ends hq
      dsimp only at h
      rcases h with eq|eq|eq|eq
      · exact (hi (eq ▸ ha)).elim
      · exact (hj (eq ▸ ha)).elim
      · exact (hi (eq ▸ hb)).elim
      · exact (hj (eq ▸ hb)).elim
    · exact ih hq hr

namespace Model
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β] {P : Model G β}
  {T : Finset (Fin n)}

theorem even_arguments {ι : Type} (A : Finset ι) (h : ι → Fin n) (p : Fin m → Bool)
    (cong : ∀ v, Even ((∑ i ∈ A, if h i = v then 1 else 0) +
      ∑ e ∈ P.treeEdges T, countAt G v e * (p e).toNat)) : Even A.card := by
  have total : Even (∑ v, ((∑ i ∈ A, if h i = v then (1:ℕ) else 0) +
      ∑ e ∈ P.treeEdges T, countAt G v e * (p e).toNat)) := by
    apply even_sum
    exact fun v _ => cong v
  rw [sum_add_distrib,sum_comm,Nat.even_add] at total
  have one : (∑ i ∈ A, ∑ v, if h i = v then (1:ℕ) else 0) = A.card := by simp
  rw [one] at total
  apply total.mpr
  rw [sum_comm]
  apply even_sum
  intro e _
  rw [← sum_mul]
  have two : (∑ v, countAt G v e) = 2 := by
    simp only [countAt_link (G.links_edge e),sum_add_distrib]
    simp
  rw [two]
  exact ⟨_,two_mul _⟩

end Model
end TriangleFree.Forest
