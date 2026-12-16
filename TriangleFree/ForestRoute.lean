-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestRoot

@[expose] public section

/-! Simple paths of eligible edges. The three indices record total
weight, total rebate, and minimum pair loss. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v : Fin n} {U : Finset (Fin n)} {W B L : ℚ} {e : Fin m}

inductive Route (P : Model G β) : Fin n → Fin n → Finset (Fin n) → ℚ → ℚ → ℚ → Prop
  | point (i : Fin n) : Route P i i {i} 0 0 (P.z i)
  | step {i j k : Fin n} {U : Finset (Fin n)} {W B L : ℚ} {e : Fin m}
    (h : G.Links e i j) (ht : P.Eligible e) (hi : i ∉ U)
    (tail : Route P j k U W B L) :
    Route P i k (insert i U) (P.w e + W) (P.rebate i j + B) (min (P.rho i j) L)

theorem Route.first (p : P.Route i k U W B L) : i ∈ U := by
  cases p <;> simp

theorem Route.last (p : P.Route i k U W B L) : k ∈ U := by
  induction p with
  | point => simp
  | step _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

theorem Route.price_le (p : P.Route i k U W B L) (l : P.Laws) :
    L ≤ P.rho i k ∧ L ≤ P.z i ∧ L ≤ P.z k := by
  have bound : L ≤ P.rho i k := by
    induction p with
    | point => rw [P.rho_self]
    | step _ _ _ _ ih =>
      exact le_trans (min_le_min le_rfl ih) (P.rho_min l.exchange l.slack _ _ _)
  exact ⟨bound,bound.trans (P.rho_le l.exchange l.slack _ _),
    (bound.trans_eq (P.rho_symm i k)).trans (P.rho_le l.exchange l.slack _ _)⟩

theorem Route.short (p : P.Route i k U W B L) (l : P.Laws) :
    (∑ v ∈ U, P.z v) - B - W ≤ L := by
  induction p with
  | point => simp
  | @step i j k U W B L e h ht hi t ih =>
    rw [Finset.sum_insert hi]
    have hr := P.rho_eq h ht
    have h₁ := (t.price_le l).2.1
    have h₂ : P.rho i j ≤ P.z j := (P.rho_symm i j).le.trans (P.rho_le l.exchange l.slack _ _)
    unfold rebate
    apply le_min <;> linarith

theorem Route.append (p : P.Route i j U W B L) (l : P.Laws)
    (h : G.Links e j k) (ht : P.Eligible e) (hk : k ∉ U) :
    P.Route i k (insert k U) (P.w e + W) (P.rebate j k + B) (min (P.rho j k) L) := by
  induction p with
  | @point i =>
    have h₁ := P.rho_le l.exchange l.slack i k
    have h₂ := P.rho_le l.exchange l.slack k i
    rw [Finset.pair_comm k i, min_eq_left h₁]
    have u := Route.step h ht (by simpa using h.ne) (Route.point k)
    rw [← P.rho_symm i k] at h₂
    rwa [min_eq_left h₂] at u
  | @step i j v U W B L f g gt hi _ ih =>
    obtain ⟨hne,hk'⟩ : k ≠ i ∧ k ∉ U := by simpa using hk
    have r := Route.step g gt (by simp [hne.symm,hi]) (ih h hk')
    rw [Finset.insert_comm k i, add_left_comm (P.w e), add_left_comm (P.rebate v k),
      min_left_comm (P.rho v k)]
    exact r

theorem Route.reverse (p : P.Route i j U W B L) (l : P.Laws) :
    P.Route j i U W B L := by
  induction p with
  | point => exact .point _
  | @step i j k U W B L e h ht hi _ ih =>
    rw [P.rebate_symm i j, P.rho_symm i j]
    exact ih.append l h.symm ht hi

theorem weight_gap (P : Model G β) (h : G.Links e i j) (ht : P.Eligible e) :
    P.rho i j < P.w e := by
  have hq := ht.1
  rw [P.q_eq h] at hq
  linarith [P.rho_eq h ht]

end TriangleFree.Forest.Model
