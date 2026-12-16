-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ArgumentBase

@[expose] public section

/-! Extract a pair of argument labels by count exchange. Distinct labels
may address the same vertex. The second label is selected from the
residual set, so that a label is never used twice. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ} {ι : Type} [DecidableEq ι] (T : Finset (Fin n)) (f : ι → Fin n)
    {A : Finset ι} {i j : ι}

theorem demand_erase (hi : i ∈ A) :
    demand T f (A.erase i) = demand T f A - changeSlot T (f i) := by
  rw [eq_sub_iff_add_eq,← demand_insert T f (notMem_erase i A),insert_erase hi]

theorem demand_pair (ne : i ≠ j) :
    demand T f {i,j} = del T + (changeSlot T (f i) + changeSlot T (f j)) := by
  simp [demand,ne]

variable {T f} {v : Fin n}

omit [DecidableEq ι] in
theorem demand_below (h : demand T f A v < del T v) : v ∈ T := by
  by_contra out
  simp [demand_apply,del,out] at h
  exact h.not_ge (Nat.cast_nonneg _)

omit [DecidableEq ι] in
theorem demand_above (h : del T v < demand T f A v) : v ∉ T := by
  intro hv
  simp [demand_apply,del,hv] at h
  exact h.not_ge (sub_le_self _ (Nat.cast_nonneg _))

namespace Model
variable {m : ℕ} {G : Graph n m} {β : Type} (P : Model G β) {x y : Word m × β}

theorem take_partner (hi : i ∈ A) (diff : demand T f (A.erase i) v ≠ del T v)
    (out : P.Output x y (demand T f A) (del T)
      (demand T f A - (changeSlot T (f i) + changeSlot T v))
      (del T + (changeSlot T (f i) + changeSlot T v))) :
    ∃ j ∈ A, j ≠ i ∧ P.Output x y (demand T f A) (del T)
      (demand T f ((A.erase i).erase j)) (demand T f {i,j}) := by
  have ne : ((A.erase i).filter fun j => f j = v).Nonempty := by
    by_contra none
    have empty := not_nonempty_iff_eq_empty.mp none
    apply diff
    simp [demand_apply,empty,del]
  obtain ⟨j,hj⟩ := ne
  obtain ⟨hj',rfl⟩ := mem_filter.mp hj
  obtain ⟨ji,ja⟩ := mem_erase.mp hj'
  refine ⟨j,ja,ji,?_⟩
  rw [demand_erase T f hj',demand_erase T f hi,sub_sub,demand_pair T f ji.symm]
  exact out

theorem take_two (ev : P.EvenExchange) (hi : i ∈ A) (pair : Pairable (demand T f A))
    (hx : P.Valid (demand T f A) x) (hy : P.Valid (del T) y) :
    ∃ j ∈ A, j ≠ i ∧ P.Output x y (demand T f A) (del T)
      (demand T f ((A.erase i).erase j)) (demand T f {i,j}) := by
  have count : (0 : ℚ) < ((A.filter fun t => f t = f i).card : ℚ) := by
    exact_mod_cast card_pos.mpr (show (A.filter fun t => f t = f i).Nonempty from
      ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
  have away (v : Fin n) (ne : v ≠ f i) (h : demand T f A v ≠ del T v) :
      demand T f (A.erase i) v ≠ del T v := by
    simpa [demand_erase T f hi,changeSlot,ite_apply,slot,ne] using h
  by_cases inside : f i ∈ T
  · have lt : demand T f A (f i) < del T (f i) := by
      rw [demand_apply,ite_eq_left inside,del,ite_eq_left inside]
      linarith
    rcases ev (pairable_del T) pair lt hy hx with
      ⟨h,out⟩ | ⟨v,ne,h,out⟩ | ⟨v,h,out⟩
    · refine P.take_partner (v := f i) hi ?_ ?_
      · simp only [demand_erase T f hi,changeSlot,ite_eq_left inside,Pi.sub_apply,
          Pi.neg_apply,slot,ite_true]
        linarith
      · simp only [changeSlot,ite_eq_left inside]
        convert out.swap_in.swap_out using 1 <;> abel
    · refine P.take_partner hi (away v ne h.ne) ?_
      simp only [changeSlot,ite_eq_left inside,ite_eq_left (demand_below h)]
      convert out.swap_in.swap_out using 1 <;> abel
    · have ne : v ≠ f i := fun eq => demand_above h (eq.symm ▸ inside)
      refine P.take_partner hi (away v ne h.ne') ?_
      simp only [changeSlot,ite_eq_left inside,ite_eq_right (demand_above h)]
      convert out.swap_in.swap_out using 1 <;> abel
  · have lt : del T (f i) < demand T f A (f i) := by
      rw [demand_apply,ite_eq_right inside,del,ite_eq_right inside]
      exact count
    rcases ev pair (pairable_del T) lt hx hy with
      ⟨h,out⟩ | ⟨v,ne,h,out⟩ | ⟨v,h,out⟩
    · refine P.take_partner (v := f i) hi ?_ ?_
      · simp only [demand_erase T f hi,changeSlot,ite_eq_right inside,Pi.sub_apply,
          slot,ite_true]
        linarith
      · simpa only [changeSlot,ite_eq_right inside] using out
    · refine P.take_partner hi (away v ne h.ne') ?_
      simpa only [changeSlot,ite_eq_right inside,ite_eq_right (demand_above h)] using out
    · have ne : v ≠ f i := fun eq => inside (eq ▸ demand_below h)
      refine P.take_partner hi (away v ne h.ne) ?_
      simp only [changeSlot,ite_eq_right inside,ite_eq_left (demand_below h)]
      convert out using 1 <;> abel

end Model
end TriangleFree.Forest
