-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Support
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Simple graphs with numbered edges. The enumeration of feasible words
is a mathematical specification, never a step in the reduction. -/
namespace TriangleFree
variable {n m : ℕ}

structure Graph (n m : ℕ) where
  edge : Fin m → Fin n × Fin n
  ordered : ∀ i, (edge i).1 < (edge i).2
  simple : Function.Injective edge

namespace Graph
variable (G : Graph n m)

def incidence (v : Fin n) : Vec m :=
  fun i => if (G.edge i).1 = v ∨ (G.edge i).2 = v then 1 else 0

def degree (X : Word m) (v : Fin n) := value (G.incidence v) X

/-- All three edges of a sorted triple a < b < c. The index order is
ab, ac, bc. Strict inequalities follow from Graph.ordered. -/
def Triangle (i j k : Fin m) : Prop :=
  (G.edge i).1 = (G.edge j).1 ∧ (G.edge i).2 = (G.edge k).1 ∧
  (G.edge j).2 = (G.edge k).2

def Feasible (X : Word m) : Prop :=
  (∀ v, G.degree X v ≤ 2) ∧
  ∀ i j k, G.Triangle i j k → X i = true → X j = true → X k = false

def Factor (X : Word m) : Prop := G.Feasible X ∧ ∀ v, G.degree X v = 2

noncomputable def family : Finset (Word m) := by
  classical
  exact Finset.univ.filter G.Feasible

@[simp] theorem mem_family (X : Word m) : X ∈ G.family ↔ G.Feasible X := by
  classical
  simp [family]

def emptyWord : Word m := fun _ => false
def single (e : Fin m) : Word m := fun i => decide (i = e)

theorem degree_empty (v : Fin n) : G.degree emptyWord v = 0 := by
  simp [degree, value, emptyWord, bit]

theorem empty_feasible : G.Feasible emptyWord := by
  exact ⟨fun v => by rw [degree_empty]; norm_num, fun _ _ _ _ _ _ => rfl⟩

theorem single_feasible (e : Fin m) : G.Feasible (single e) := by
  constructor
  · intro v
    unfold degree value
    simp [single, bit]
    unfold incidence
    split <;> norm_num
  · intro i j k ht hi hj
    simp [single] at hi hj
    subst i
    subst j
    have := G.ordered k
    exact (this.ne (ht.2.1.symm.trans ht.2.2)).elim

def lower (e : Fin m) : Vec m := fun i => if i = e then -1 else 0

theorem dot_lower (e : Fin m) (y : Vec m) : dot (lower e) y = -y e := by
  simp [dot, lower]

/-- Rows of the elementary inequalities tight at the incumbent. -/
def rows (M : Word m) (a : Vec m) : Prop :=
  (∃ i, M i = false ∧ a = lower i) ∨ (∃ v, G.degree M v = 2 ∧ a = G.incidence v)

def Local (M : Word m) (y : Vec m) : Prop :=
  (∀ i, M i = false → 0 ≤ y i) ∧
  (∀ v, G.degree M v = 2 → dot (G.incidence v) y ≤ 0)

def Covered (M : Word m) (w : Vec m) : Prop :=
  (∀ i, ∃ N ∈ ties G.family M w, N i = true) ∧
  (∀ v, ∃ N ∈ ties G.family M w, G.degree N v < 2)

theorem rows_valid {M : Word m} {y : Vec m} (hy : G.Local M y) (a : Vec m)
    (ha : G.rows M a) : dot a y ≤ 0 ∧ (∀ Z ∈ G.family, dot a (diff M Z) ≤ 0) ∧
        ∃ N ∈ G.family, dot a (diff M N) < 0 := by
  rcases ha with ⟨e, he, rfl⟩ | ⟨v, hv, rfl⟩
  · refine ⟨by rw [dot_lower]; exact neg_nonpos.mpr (hy.1 e he), ?_,
      single e, (G.mem_family _).mpr (G.single_feasible e), ?_⟩
    · intro Z _
      rw [dot_lower]
      simp [diff, he, bit]
      split <;> simp
    · simp [dot_lower, diff, single, bit, he]
  · refine ⟨hy.2 v hv, ?_, emptyWord, (G.mem_family _).mpr G.empty_feasible, ?_⟩
    · intro Z hZ
      rw [dot_diff, sub_nonpos]
      exact (((G.mem_family Z).mp hZ).1 v).trans hv.ge
    · rw [dot_diff]
      change G.degree emptyWord v - G.degree M v < 0
      rw [degree_empty, hv]
      norm_num

theorem covered_of_rich {M : Word m} {w : Vec m}
    (hw : Best G.family w M) (hr : Rich G.family M (G.rows M) w) : G.Covered M w := by
  have hm := (mem_ties _ _ _ _).mpr (show M ∈ G.family ∧ value w M = value w M from ⟨hw.1,rfl⟩)
  constructor
  · intro e
    cases he : M e with
    | true => exact ⟨M, hm, he⟩
    | false =>
      obtain ⟨N, hn, hs⟩ := hr (lower e) (Or.inl ⟨e, he, rfl⟩)
      refine ⟨N, hn, ?_⟩
      cases h : N e
      · simp [dot_lower, diff, he, h] at hs
      · rfl
  · intro v
    rcases lt_or_eq_of_le (((G.mem_family _).mp hw.1).1 v) with lt | eq
    · exact ⟨M, hm, lt⟩
    obtain ⟨N, hn, hs⟩ := hr (G.incidence v) (Or.inr ⟨v, eq, rfl⟩)
    rw [dot_diff, sub_neg] at hs
    exact ⟨N, hn, lt_of_lt_of_eq hs eq⟩

/-- It suffices to prove the weight bound when every edge occurs in some
optimum and each vertex is slack in some optimum. No facets are required. -/
theorem supports_of_covered {M : Word m} {y : Vec m} (hy : G.Local M y)
    (bound : ∀ w, Best G.family w M → G.Covered M w → dot w y ≤ 0) :
    Supports G.family M y :=
  supports_of_rich (G.rows_valid hy) fun w hw hr => bound w hw (G.covered_of_rich hw hr)

end Graph
end TriangleFree
