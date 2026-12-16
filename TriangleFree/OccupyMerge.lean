-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyBase
public import TriangleFree.OccupyBitsBase

@[expose] public section

/-! Ordinary packets, occupancy bits and slack form three summands.
Only the middle summand carries tags and only the first carries cost. -/
namespace TriangleFree.Forest.Tag
open Finset Graph
variable {n m l : ℕ} {ι κ τ : Type} {r s : Vec n} {X Y : Word l}

def triSum {α : Type} (a : ι → α) (b : κ → α) (c : τ → α) : ι ⊕ κ ⊕ τ → α :=
  Sum.elim a (Sum.elim b c)

theorem tri_total {α : Type} [AddCommMonoid α] (a : ι → α) (b : κ → α) (c : τ → α)
    (U : Finset (ι ⊕ κ ⊕ τ)) :
    ∑ i ∈ U, triSum a b c i = (∑ i ∈ U.toLeft, a i) + (∑ i ∈ U.toRight.toLeft, b i)
      + ∑ i ∈ U.toRight.toRight, c i := by
  have e := sum_disjSum U.toLeft U.toRight (triSum a b c)
  rw [toLeft_disjSum_toRight] at e
  have g := sum_disjSum U.toRight.toLeft U.toRight.toRight (fun j => triSum a b c (.inr j))
  rw [toLeft_disjSum_toRight] at g
  rw [e,g,add_assoc]
  rfl

theorem MatchAt.first {a : ι → Vec n} {b : κ → Vec n} {c : τ → Vec n}
    {D E : Finset (ι ⊕ κ ⊕ τ)} (h : MatchAt r s (triSum a b c) D E) :
    MatchAt r s a D.toLeft E.toLeft := by
  intro v hv i hi
  rw [mem_toLeft,mem_toLeft]
  exact h v hv (.inl i) hi

theorem Changed.middle {t : κ → Finset (Fin l)}
    {A C : Word l} {D E : Finset (ι ⊕ κ ⊕ τ)}
    (h : Changed (triSum (fun _ => ∅) t (fun _ => ∅)) X Y A C D E) :
    Changed t X Y A C D.toRight.toLeft E.toRight.toLeft := by
  refine ⟨h.1,fun i a ha => ?_⟩
  rw [mem_toLeft,mem_toLeft,mem_toRight,mem_toRight]
  exact h.2 (.inr (.inl i)) a ha

theorem caps (G : Graph n m) (Z : Word m) (f : Fin l → Fin n) (A : Word l)
    (hr : ∀ v, ∃ t : ℕ, r v = t) (hx : ∀ v, G.degree Z v + load f A v + r v ≤ 2) :
    (∀ v, G.degree Z v ≤ 2) ∧ (∀ v, r v = 2 → G.degree Z v = 0) ∧
      (∀ v, r v = 2 → load f A v = 0) := by
  have g (v : Fin n) : 0 ≤ G.degree Z v := by
    obtain ⟨k,h⟩ := degree_nat G Z v
    rw [h]; positivity
  have p (v : Fin n) : 0 ≤ load f A v := by
    obtain ⟨k,h⟩ := load_natural f A v
    rw [h]; positivity
  refine ⟨fun v => ?_,fun v h => ?_,fun v h => ?_⟩
  · obtain ⟨k,h⟩ := hr v
    linarith [hx v,p v,Nat.cast_nonneg (α := ℚ) k]
  · linarith [hx v,p v,g v]
  · linarith [hx v,p v,g v]

theorem merge_columns [Fintype ι] [Fintype κ] [Fintype τ]
    (a : ι → Vec n) (b : κ → Vec n) (c : τ → Vec n) (t : κ → Finset (Fin l))
    (cover : ∀ u, (∃ i, u ∈ t i) ↔ X u ≠ Y u)
    (sep : ∀ i j u, u ∈ t i → u ∈ t j → i = j)
    (total : (∑ i, a i) + (∑ i, b i) + (∑ i, c i) = s-r)
    (sa : ∀ i, Step (a i)) (sb : ∀ i, Short (b i) (t i).card) (sc : ∀ i, Step (c i))
    (ea : ∀ i, EvenStep (a i)) (eb : ∀ i, Balanced (b i) (t i).card)
    (ec : Pairable r → Pairable s → ∀ i, EvenStep (c i))
    (la : ∀ v, r v = 2 → ∀ i, a i v ≤ 0) (lb : ∀ v, r v = 2 → ∀ i, b i v ≤ 0)
    (lc : ∀ v, r v = 2 → ∀ i, c i v ≤ 0)
    (ra : ∀ v, s v = 2 → ∀ i, 0 ≤ a i v) (rb : ∀ v, s v = 2 → ∀ i, 0 ≤ b i v)
    (rc : ∀ v, s v = 2 → ∀ i, 0 ≤ c i v) :
    Columns r s X Y (triSum a b c) (triSum (fun _ => ∅) t (fun _ => ∅)) := by
  constructor
  · intro u
    rw [← cover]
    constructor
    · rintro ⟨i|i|i,h⟩
      · exact (notMem_empty _ h).elim
      · exact ⟨i,h⟩
      · exact (notMem_empty _ h).elim
    · rintro ⟨i,h⟩
      exact ⟨.inr (.inl i),h⟩
  · rintro (i|i|i) (j|j|j) u hi hj <;> simp [triSum] at hi hj ⊢
    exact sep i j u hi hj
  · rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
    exact total
  · rintro (i|i|i)
    · simpa [Short,triSum,Step] using sa i
    · exact sb i
    · simpa [Short,triSum,Step] using sc i
  · rintro hr hs (i|i|i)
    · simpa [Balanced,triSum,EvenStep] using ea i
    · exact eb i
    · simpa [Balanced,triSum,EvenStep] using ec hr hs i
  · rintro v h (i|i|i)
    · exact la v h i
    · exact lb v h i
    · exact lc v h i
  · rintro v h (i|i|i)
    · exact ra v h i
    · exact rb v h i
    · exact rc v h i

end TriangleFree.Forest.Tag
