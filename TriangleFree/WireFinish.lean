-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireEnd

@[expose] public section

namespace TriangleFree.Wiring.Panel.Layout
open Graph Finset
open scoped Classical
variable {n m : ℕ} {D : Panel n} {G : Graph n m} {w : Vec m}

def auxSites (G : Graph n m) : Fin m ⊕ Fin n ⊕ Fin n → Finset (Fin n)
  | .inl e => {(G.edge e).1,(G.edge e).2}
  | .inr (.inl v) => {v}
  | .inr (.inr v) => {v}

def site (i : Fin (n+n)) : Fin n := Fin.addCases id id i

abbrev ClosedIndex (D : Panel n) (m : ℕ) := (D.I ⊕ Fin m ⊕ Fin n ⊕ Fin n) ⊕ Fin (n+n)

def costs (L : D.Layout G w) : ClosedIndex D m → Vec m :=
  Sum.elim (Sum.elim L.coeff (fun _ => 0)) (fun _ => 0)

theorem costs_total (L : D.Layout G w) (e : Fin m) :
    ∑ i : ClosedIndex D m, L.costs i e = w e := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ((∑ i, L.coeff i e) + (∑ _ : Fin m ⊕ Fin n ⊕ Fin n, (0 : ℚ))) +
    (∑ _ : Fin (n+n), (0 : ℚ)) = _
  rw [L.total,sum_const_zero,sum_const_zero,add_zero,add_zero]

/-- Every physical star and every unpriced edge gets its own reader,
including both copies of a slack edge. None takes any edge credit. -/
noncomputable def finish (L : D.Layout G w) : (D.complete G).Layout G w where
  B := Sum.elim (Sum.elim L.B (fun _ => ∅)) (fun _ => ∅)
  C := Sum.elim (Sum.elim L.C (auxSites G)) (fun i => {site i})
  bd := by
    have singleton (v : Fin n) : 77 * (∅ : Finset (Fin n)).card + 25 * ({v} : Finset _).card ≤ 154 := by simp
    rintro ((i|e|v|v)|v)
    · exact L.bd i
    · change 77 * (∅ : Finset (Fin n)).card + 25 * ({(G.edge e).1,(G.edge e).2} : Finset _).card ≤ 154
      simp only [card_empty,mul_zero,zero_add]
      exact (Nat.mul_le_mul_left 25 card_le_two).trans (by decide)
    · exact singleton v
    · exact singleton v
    · exact singleton (site v)
  coeff := L.costs
  total := L.costs_total
  cover := by
    rintro ((i|u)|v) e h
    · exact L.cover i e h
    all_goals exact False.elim (h rfl)

theorem finish_coeff (L : D.Layout G w) (i : D.I) :
    L.finish.coeff (.inl (.inl i)) = L.coeff i := rfl

end TriangleFree.Wiring.Panel.Layout
