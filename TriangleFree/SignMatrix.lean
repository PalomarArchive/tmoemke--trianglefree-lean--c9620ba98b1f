-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignFibers
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
Sign every odd incidence of the component degree matrix. Rows are
components, columns are vertices. An even incidence receives label zero.
The prescribed pairs can use only the two blue edges of a vertex.
-/

namespace TriangleFree.Signs
open Finset
variable {C V : Type*} [Fintype C] [Fintype V]

abbrev Inc (d : C → V → ℕ) := {p : C × V // Odd (d p.1 p.2)}

variable (d : C → V → ℕ) [DecidableEq C] [DecidableEq V]

omit [DecidableEq V] in
theorem row_card (c : C) :
    (univ.filter fun p : Inc d => p.val.1 = c).card =
      (univ.filter fun v => Odd (d c v)).card := by
  refine card_bij (fun p _ => p.val.2) ?_ ?_ ?_
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    exact mem_filter.mpr ⟨mem_univ _,p.property⟩
  · intro p hp q hq h
    exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h)
  · intro v hv
    exact ⟨⟨(c,v),(mem_filter.mp hv).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

omit [DecidableEq C] in
theorem col_card (v : V) :
    (univ.filter fun p : Inc d => p.val.2 = v).card =
      (univ.filter fun c => Odd (d c v)).card := by
  refine card_bij (fun p _ => p.val.1) ?_ ?_ ?_
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    exact mem_filter.mpr ⟨mem_univ _,p.property⟩
  · intro p hp q hq h
    exact Subtype.ext (Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro c hc
    exact ⟨⟨(c,v),(mem_filter.mp hc).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

variable (R : V → C → C → Prop)

def prescribed (p q : Inc d) := p.val.2 = q.val.2 ∧ R p.val.2 p.val.1 q.val.1

omit [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] in
theorem prescription (hR : ∀ v, Prescription (R v)) : Prescription (prescribed d R) := by
  constructor
  · rintro p q ⟨e,h⟩
    exact ⟨e.symm, by rw [← e]; exact (hR _).swap h⟩
  · rintro p q ⟨_,h⟩ e
    subst q
    exact (hR _).free h rfl
  · rintro p q r ⟨e,h⟩ ⟨e',h'⟩
    exact Subtype.ext (Prod.ext ((hR _).unique h h') (e.symm.trans e'))

def pad (z : Inc d → ℤ) (c : C) (v : V) : ℤ :=
  if h : Odd (d c v) then z ⟨(c,v),h⟩ else 0

omit [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] in
theorem pad_apply (z : Inc d → ℤ) (p : Inc d) : pad d z p.val.1 p.val.2 = z p := by
  simp only [pad, p.property, dite_true]

omit [DecidableEq V] in
theorem pad_row (z : Inc d → ℤ) (c : C) :
    ∑ p : Inc d with p.val.1 = c, z p = ∑ v, pad d z c v := by
  have eq : ∑ v with Odd (d c v), pad d z c v = ∑ v, pad d z c v := by
    refine sum_subset (filter_subset _ _) ?_
    intro v hv hn
    simp [pad,show ¬ Odd (d c v) from fun h => hn (mem_filter.mpr ⟨hv,h⟩)]
  rw [← eq]
  refine sum_bij (fun p _ => p.val.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    exact mem_filter.mpr ⟨mem_univ _,p.property⟩
  · intro p hp q hq h
    exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h)
  · intro v hv
    exact ⟨⟨(c,v),(mem_filter.mp hv).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro p hp
    rw [← (mem_filter.mp hp).2, pad_apply]

omit [DecidableEq C] in
theorem pad_col (z : Inc d → ℤ) (v : V) :
    ∑ p : Inc d with p.val.2 = v, z p = ∑ c, pad d z c v := by
  have eq : ∑ c with Odd (d c v), pad d z c v = ∑ c, pad d z c v := by
    refine sum_subset (filter_subset _ _) ?_
    intro c hc hn
    simp [pad,show ¬ Odd (d c v) from fun h => hn (mem_filter.mpr ⟨hc,h⟩)]
  rw [← eq]
  refine sum_bij (fun p _ => p.val.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    exact mem_filter.mpr ⟨mem_univ _,p.property⟩
  · intro p hp q hq h
    exact Subtype.ext (Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro c hc
    exact ⟨⟨(c,v),(mem_filter.mp hc).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro p hp
    rw [← (mem_filter.mp hp).2, pad_apply]

structure Labeling (s : C → V → ℤ) : Prop where
  active : ∀ c v, Odd (d c v) → s c v = 1 ∨ s c v = -1
  off : ∀ c v, ¬Odd (d c v) → s c v = 0
  row : ∀ c, ∑ v, s c v = 0
  col : ∀ v, ∑ c, s c v = 0
  force : ∀ v c b, Odd (d c v) → Odd (d b v) → R v c b → s b v = -s c v

theorem matrix_signs
    (er : ∀ c, Even (∑ v, d c v))
    (ec : ∀ v, Even (∑ c, d c v))
    (hR : ∀ v, Prescription (R v)) :
    ∃ s : C → V → ℤ, Labeling d R s := by
  obtain ⟨z,unit,row,col,pair⟩ := signs
    (fun p : Inc d => p.val.1) (fun p => p.val.2) (prescribed d R)
    (fun c => by rw [row_card]; exact even_count _ (er c))
    (fun v => by rw [col_card]; exact even_count _ (ec v))
    (prescription d R hR) (fun _ _ h => h.1)
  refine ⟨pad d z, ?_, ?_, fun c => (pad_row d z c).symm.trans (row c),
    fun v => (pad_col d z v).symm.trans (col v), ?_⟩
  · intro c v h
    simpa only [pad,h,dite_true] using unit ⟨(c,v),h⟩
  · intro c v h
    simp [pad,h]
  · intro v c b hc hb h
    simpa only [pad,hc,hb,dite_true] using pair ⟨(c,v),hc⟩ ⟨(b,v),hb⟩ ⟨rfl,h⟩

omit [DecidableEq C] in
theorem Labeling.opposite {d : C → V → ℕ} {R : V → C → C → Prop} {s : C → V → ℤ}
    (hs : Labeling d R s) (c : C) {u v : V} (uv : u ≠ v)
    (outside : ∀ w, w ≠ u → w ≠ v → ¬ Odd (d c w)) :
    s c u = -s c v := by
  have h : ∑ w ∈ ({u,v} : Finset V), s c w = ∑ w, s c w := by
    refine sum_subset (subset_univ _) ?_
    intro w _ hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact hs.off c w (outside w hn.1 hn.2)
  rw [hs.row, sum_insert (by simpa using uv), sum_singleton] at h
  exact eq_neg_of_add_eq_zero_left h

omit [DecidableEq C] in
theorem Labeling.opposite_of_two {d : C → V → ℕ} {R : V → C → C → Prop} {s : C → V → ℤ}
    (hs : Labeling d R s) (c : C) {u v : V} (uv : u ≠ v)
    (hu : Odd (d c u)) (hv : Odd (d c v))
    (small : (univ.filter fun w => Odd (d c w)).card ≤ 2) :
    s c u = -s c v := by
  refine hs.opposite c uv ?_
  intro w wu wv hw
  exact wv (unique_companion small (mem_filter.mpr ⟨mem_univ _,hu⟩)
    (mem_filter.mpr ⟨mem_univ _,hw⟩) (mem_filter.mpr ⟨mem_univ _,hv⟩) wu.symm uv)

end TriangleFree.Signs
