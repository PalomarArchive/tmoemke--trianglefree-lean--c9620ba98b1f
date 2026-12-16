-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Graph

@[expose] public section

/-! A page is specified by its three edge identifiers. A partial replacement
of the graph may also occupy capacity and contribute to the objective. -/
namespace TriangleFree.Graph
variable {n m : ℕ} (G : Graph n m)

abbrev Page := {e : Finset (Fin m) // ∃ i j k, G.Triangle i j k ∧ e = {i,j,k}}

noncomputable instance pageFintype : Fintype G.Page := by
  classical
  unfold Page
  infer_instance

def Avoids (T : Finset G.Page) (X : Word m) : Prop :=
  ∀ K ∈ T, ¬∀ e ∈ K.val, X e = true

structure Occupancy (n : ℕ) (β : Type) where
  load : β → Fin n → ℚ
  score : β → ℚ
  nonneg : ∀ b v, 0 ≤ load b v
  empty : ∃ b, (∀ v, load b v = 0) ∧ score b = 0

def Admits {β : Type} (X : Word m) (O : Occupancy n β) (b : β) (r : Fin n → ℚ) : Prop :=
  ∀ v, G.degree X v + O.load b v + r v ≤ 2

def vacuous (n : ℕ) : Occupancy n Unit where
  load _ _ := 0
  score _ := 0
  nonneg _ _ := le_rfl
  empty := ⟨(), fun _ => rfl, rfl⟩

theorem feasible_iff_avoids (X : Word m) :
    G.Feasible X ↔ G.Admits X (vacuous n) () 0 ∧ G.Avoids Finset.univ X := by
  simp only [Feasible, Admits, vacuous, Pi.zero_apply, add_zero, and_congr_right_iff]
  intro _
  constructor
  · intro h K _ hK
    obtain ⟨i,j,k,ht,he⟩ := K.property
    rw [he] at hK
    have := h i j k ht (hK i (by simp)) (hK j (by simp))
    exact Bool.false_ne_true (this.symm.trans (hK k (by simp)))
  · intro h i j k hijk hi hj
    cases hk : X k
    · rfl
    · exact (h ⟨{i,j,k}, i,j,k,hijk,rfl⟩ (Finset.mem_univ _)
        (by simp [hi,hj,hk])).elim

end TriangleFree.Graph
