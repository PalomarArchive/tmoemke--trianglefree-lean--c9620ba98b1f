-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageData

@[expose] public section

/-! Reservation optima for arbitrary finite occupancy data and a chosen
set of prescribed triangles. The exchange hypotheses below involve only
the labels needed for the forest argument. -/
namespace TriangleFree.Forest
variable {n m : ℕ} {G : Graph n m} {β : Type}

structure Model (G : Graph n m) (β : Type) where
  O : Graph.Occupancy n β
  T : Finset G.Page
  w : Vec m

def slot (i : Fin n) : Vec n := fun j => if j = i then 1 else 0
def del (s : Finset (Fin n)) : Vec n := fun i => if i ∈ s then 2 else 0

theorem del_le (s : Finset (Fin n)) (i : Fin n) : del s i ≤ 2 := by
  unfold del
  split <;> norm_num

theorem del_nonneg (s : Finset (Fin n)) (i : Fin n) : 0 ≤ del s i := by
  unfold del
  split <;> norm_num

@[simp] theorem del_empty : del (∅ : Finset (Fin n)) = 0 := by
  funext i
  simp [del]

theorem del_single (i : Fin n) : del {i} = slot i + slot i := by
  funext j
  by_cases h : j = i <;> norm_num [del, slot, h]

theorem slot_le (i j : Fin n) : slot i j ≤ 1 := by
  unfold slot
  split <;> norm_num

theorem slot_nonneg (i j : Fin n) : 0 ≤ slot i j := by
  unfold slot
  split <;> norm_num

theorem pair_le (i j k : Fin n) : (slot i + slot j) k ≤ 2 := by
  simp only [Pi.add_apply]
  linarith [slot_le i k, slot_le j k]

namespace Model
variable (P : Model G β)

def Valid (r : Vec n) (x : Word m × β) : Prop :=
  G.Avoids P.T x.1 ∧ G.Admits x.1 P.O x.2 r

def pay (x : Word m × β) : ℚ := value P.w x.1 + P.O.score x.2

theorem valid_down {x : Word m × β} {r s : Vec n} (h : P.Valid r x)
    (hs : ∀ i, s i ≤ r i) : P.Valid s x :=
  ⟨h.1, fun i => le_trans (add_le_add_right (hs i) _) (h.2 i)⟩

theorem valid_empty (r : Vec n) (hr : ∀ i, r i ≤ 2) : ∃ x, P.Valid r x := by
  obtain ⟨b,hb,_⟩ := P.O.empty
  refine ⟨(Graph.emptyWord,b), ?_, fun i => ?_⟩
  · intro K _ hall
    obtain ⟨i,j,k,_,he⟩ := K.property
    exact Bool.false_ne_true (hall i (by simp [he]))
  · simpa [G.degree_empty, hb] using hr i

variable [Fintype β]

noncomputable def candidates (r : Vec n) : Finset (Word m × β) := by
  classical
  exact Finset.univ.filter (P.Valid r)

theorem mem_candidates (r : Vec n) (x : Word m × β) :
    x ∈ P.candidates r ↔ P.Valid r x := by
  classical
  simp [candidates]

noncomputable def opt (r : Vec n) : ℚ := by
  classical
  exact if h : (P.candidates r).Nonempty then (P.candidates r).sup' h P.pay else 0

theorem opt_exists (r : Vec n) (hr : ∀ i, r i ≤ 2) :
    ∃ x, P.Valid r x ∧ P.pay x = P.opt r := by
  obtain ⟨x,hx⟩ := P.valid_empty r hr
  have hn : (P.candidates r).Nonempty := ⟨x, (P.mem_candidates r x).mpr hx⟩
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup' hn P.pay
  refine ⟨a, (P.mem_candidates r a).mp ha, ?_⟩
  simp [opt, hn, he]

theorem pay_le {x : Word m × β} {r : Vec n} (hx : P.Valid r x) : P.pay x ≤ P.opt r := by
  have hm := (P.mem_candidates r x).mpr hx
  have hn : (P.candidates r).Nonempty := ⟨x,hm⟩
  simp only [opt, dite_eq_left hn]
  exact Finset.le_sup' P.pay hm

noncomputable def loss (s : Finset (Fin n)) : ℚ := P.opt 0 - P.opt (del s)
noncomputable def rho (i j : Fin n) : ℚ := P.opt 0 - P.opt (slot i + slot j)
noncomputable def z (i : Fin n) : ℚ := P.loss {i}
noncomputable def q (e : Fin m) : ℚ := 2 * P.w e - P.loss {(G.edge e).1, (G.edge e).2}
noncomputable def rebate (i j : Fin n) : ℚ := P.z i + P.z j - P.loss {i,j}

omit [Fintype β] in
theorem feasible_down {r : Vec n} {x : Word m × β} (hx : P.Valid r x)
    (h : ∀ i, 0 ≤ r i) : P.Valid 0 x := P.valid_down hx h

/-- At deleted vertices, multiplicities of individual ordinary edges
are preserved. No new ordinary edge may appear anywhere. -/
def Output (x y : Word m × β) (r s r' s' : Vec n) : Prop :=
  ∃ a b, P.Valid r' a ∧ P.Valid s' b ∧ P.pay x + P.pay y ≤ P.pay a + P.pay b ∧
    (∀ e, x.1 e = false → y.1 e = false → a.1 e = false ∧ b.1 e = false) ∧
    ∀ e v, G.incidence v e = 1 → (r v = 2 ∨ s v = 2) →
      bit (a.1 e) + bit (b.1 e) = bit (x.1 e) + bit (y.1 e)

/-- Consequences of reservation exchange for two double deletions,
and for an ordinary pair opposite a single label with a dummy. -/
structure Exchange : Prop where
  two : ∀ {s : Finset (Fin n)} {i j : Fin n} {x y : Word m × β},
    i ∉ s → j ∉ s → i ≠ j →
    P.Valid (del (insert i s)) x → P.Valid (del (insert j s)) y →
    P.Output x y (del (insert i s)) (del (insert j s)) (del (insert i (insert j s))) (del s) ∨
    P.Output x y (del (insert i s)) (del (insert j s))
      (del s + slot i + slot j) (del s + slot i + slot j)
  odd : ∀ {i j k : Fin n} {x y : Word m × β},
    i ≠ j → k ≠ j → P.Valid (slot i + slot k) x → P.Valid (slot j) y →
    P.Output x y (slot i + slot k) (slot j) (slot i + slot j) (slot k) ∨
    P.Output x y (slot i + slot k) (slot j) (slot k + slot j) (slot i) ∨
    P.Output x y (slot i + slot k) (slot j) (slot i + slot k + slot j) 0

end Model
end TriangleFree.Forest
