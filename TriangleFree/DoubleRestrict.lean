-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleLayout

@[expose] public section

/-! Marginalization of full assignments agrees with deletion of a query. -/
namespace TriangleFree.Query
open Finset
open scoped Classical
variable {V A Ω : Type} [DecidableEq V] [DecidableEq A] [Fintype A] [Fintype Ω]
    {k : ℕ} {P : Law V A k} {q : Ω → ℚ} {Y : Ω → V → A}

omit [DecidableEq A] [Fintype A] in
theorem same_ins {B : Finset V} {v : V} (hv : v ∉ B) (f g : V → A) (a : A) :
    SameOn (insert v B) f (Function.update g v a) ↔ f v = a ∧ SameOn B f g := by
  constructor
  · intro h
    exact ⟨by simpa using h v (mem_insert_self ..), fun u hu =>
      (h u (mem_insert_of_mem hu)).trans (same_update hv g a u hu)⟩
  · rintro ⟨eq,h⟩ u hu
    rcases mem_insert.mp hu with rfl|inside
    · simpa using eq
    · exact (h u inside).trans (same_update hv g a u inside).symm

omit [DecidableEq A] in
theorem marg_drop (q : Ω → ℚ) (Y : Ω → V → A) {B : Finset V}
    {v : V} (hv : v ∉ B) (f : V → A) :
    (∑ a, marg q Y (insert v B) (Function.update f v a)) = marg q Y B f := by
  unfold marg
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  by_cases h : SameOn B (Y o) f <;> simp [same_ins hv, h]

theorem Realizes.drop {B : Finset V} {v : V} (hv : v ∉ B) (size : B.card < k)
    (h : Realizes P q Y (insert v B)) : Realizes P q Y B := by
  intro f
  rw [← marg_drop q Y hv, ← P.step _ (by simpa) v]
  apply sum_congr rfl
  intro a _
  rw [h, stamp_update hv]

theorem Realizes.restrict {B C : Finset V} (size : C.card ≤ k) (sub : B ⊆ C)
    (h : Realizes P q Y C) : Realizes P q Y B := by
  induction C using (measure Finset.card).wf.induction with
  | h C ih =>
    by_cases le : C ⊆ B
    · rwa [Subset.antisymm sub le]
    obtain ⟨v,hv,nv⟩ := Finset.not_subset.mp le
    have low : (C.erase v).card < C.card := card_erase_lt_of_mem hv
    have small := low.trans_le size
    have h' : Realizes P q Y (insert v (C.erase v)) := by rwa [insert_erase hv]
    exact ih _ low small.le (fun u hu => mem_erase.mpr
      ⟨fun eq => nv (eq ▸ hu), sub hu⟩) (h'.drop (notMem_erase _ _) small)

end TriangleFree.Query
