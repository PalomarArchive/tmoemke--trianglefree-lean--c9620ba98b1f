-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestRoute

@[expose] public section

/-! Any two vertices in a component are joined by a simple route. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v : Fin n} {U : Finset (Fin n)} {W B L : ℚ}

def Reach (P : Model G β) (i j : Fin n) : Prop := ∃ U W B L, P.Route i j U W B L

theorem Route.suffix_of_mem (p : P.Route i j U W B L) (hv : v ∈ U) : P.Reach v j := by
  induction p with
  | point i =>
    obtain rfl := Finset.mem_singleton.mp hv
    exact ⟨_,_,_,_,.point _⟩
  | step h ht hi t ih =>
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨_,_,_,_,.step h ht hi t⟩
    · exact ih hv

theorem Reach.extend (a : P.Adj i j) (p : P.Reach j k) : P.Reach i k := by
  obtain ⟨U,_,_,_,t⟩ := p
  by_cases hi : i ∈ U
  · exact t.suffix_of_mem hi
  obtain ⟨_,h,ht⟩ := a
  exact ⟨_,_,_,_,.step h ht hi t⟩

theorem reach_iff (h : Relation.EqvGen P.Adj i j) (v : Fin n) : P.Reach i v ↔ P.Reach j v := by
  induction h with
  | rel _ _ h => exact ⟨Reach.extend h.symm,Reach.extend h⟩
  | refl _ => exact Iff.rfl
  | trans _ _ _ _ _ a b => exact a.trans b
  | symm _ _ _ a => exact a.symm

theorem reach_of_connected (h : Relation.EqvGen P.Adj i j) : P.Reach i j :=
  (reach_iff h j).mpr ⟨_,_,_,_,.point _⟩

theorem Route.pair_adj (p : P.Route i j U W B L) (ne : i ≠ j) (hu : U = {i,j}) :
    P.Adj i j := by
  cases p with
  | point => exact (ne rfl).elim
  | @step i k j U _ _ _ e h ht hi t =>
    have hk : k ∈ ({i,j} : Finset (Fin n)) := by rw [← hu]; exact Finset.mem_insert_of_mem t.first
    rcases Finset.mem_insert.mp hk with rfl | mem
    · exact (hi t.first).elim
    · rw [← Finset.mem_singleton.mp mem]
      exact ⟨e,h,ht⟩

end TriangleFree.Forest.Model
