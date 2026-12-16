-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleGraph
public import TriangleFree.QueryRows

@[expose] public section

/-! A single query at v reads both copies and both slack bits. The final
eight slots may label the four old and the four new incidences in the two
copies, respectively. Conditions on labels are supplied separately. -/
namespace TriangleFree.Graph

abbrev Small (m : ℕ) := {s : Finset (Fin m) // s.card ≤ 2}
abbrev Star (m : ℕ) := Small m × Small m × Bool × Bool × (Fin 8 → Fin 3)

variable {n m : ℕ} (G : Graph n m)

/-- A triangle may be witnessed using either endpoint of each edge.
The witnesses can repeat a question. -/
structure StarSide (s : Finset (Fin n × Star m)) (side : Star m → Small m) : Prop where
  incident : ∀ v a, (v,a) ∈ s → ∀ i ∈ (side a).val, (G.edge i).1 = v ∨ (G.edge i).2 = v
  tight : ∀ v a, (v,a) ∈ s → ((side a).val.card : ℚ) + (bit a.2.2.1 + bit a.2.2.2.1) = 2
  agree : ∀ i a b, ((G.edge i).1,a) ∈ s → ((G.edge i).2,b) ∈ s →
    (i ∈ (side a).val ↔ i ∈ (side b).val)
  avoid : ∀ i j k, G.Triangle i j k → ∀ u a v b w c, (u,a) ∈ s → (v,b) ∈ s →
    (w,c) ∈ s → i ∈ (side a).val → j ∈ (side b).val → k ∉ (side c).val

def starOK (s : Finset (Fin n × Star m)) : Prop :=
  G.StarSide s (fun a => a.1) ∧ G.StarSide s (fun a => a.2.1)

def starSpec (test : Finset (Fin n × Star m) → Prop) : Query.Spec (Fin n) (Star m) m where
  read := fun i => (G.edge i).1
  pick := fun i a => decide (i ∈ a.1.val)
  allow := fun s => G.starOK s ∧ test s

def starEdges (X : Word m) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ X i = true

@[simp] theorem mem_starEdges (X : Word m) (v : Fin n) (i : Fin m) :
    i ∈ G.starEdges X v ↔ ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ X i = true := by
  simp [starEdges]

theorem card_starEdges (X : Word m) (v : Fin n) :
    ((G.starEdges X v).card : ℚ) = G.degree X v := by
  have h : ((G.starEdges X v).card : ℚ) = ∑ _i ∈ G.starEdges X v, (1 : ℚ) := by simp
  rw [h, starEdges, Finset.sum_filter]
  unfold degree value
  apply Finset.sum_congr rfl
  intro i _
  unfold incidence bit
  cases X i <;> simp

def starPart {X : Word m} (hx : G.Feasible X) (v : Fin n) : Small m :=
  ⟨G.starEdges X v, by exact_mod_cast (G.card_starEdges X v).trans_le (hx.1 v)⟩

open DoubleWord

def encodeStar {B : DoubleWord n m} (hB : G.DoubleFeasible B) (tags : Fin n → Fin 8 → Fin 3)
    (v : Fin n) : Star m :=
  (G.starPart hB.left v, G.starPart hB.right v, slack₀ B v, slack₁ B v, tags v)

end TriangleFree.Graph
