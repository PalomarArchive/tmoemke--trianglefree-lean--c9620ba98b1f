-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EntrySmall

@[expose] public section

namespace TriangleFree
open Finset
variable {n m k : ℕ}

namespace Query
variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype V] [Fintype A]
    {s : Finset (V × A)} {D : Spec V A m} {M : Word m}

/-- Even an inconsistent record can repeat a column in a marginal row.
Every answer naming that column occurs explicitly in its record. -/
theorem marginal_multiplicity (hs : s.card < k) (v : V) (j : Fin (dim V A k)) :
    (univ.filter (fun a : A => index k (insert (v,a) s) = j)).card ≤ k := by
  let c := (Fintype.equivFin (Cell V A k)).symm j
  refine le_trans (card_le_card_of_injOn (fun a => (v,a)) ?_ ?_) c.property
  · intro a ha
    have eq := (mem_filter.mp ha).2
    have le : (insert (v,a) s).card ≤ k := (card_insert_le _ _).trans hs
    change (v,a) ∈ ((Fintype.equivFin (Cell V A k)).symm j).val
    rw [← eq,index,dite_eq_left le,Equiv.symm_apply_apply]
    exact mem_insert_self _ _
  intro a _ b _ eq
  exact (Prod.mk.inj eq).2

theorem marginal_entry (hs : s.card < k) (v : V) (j : Fin (dim V A k)) :
    SmallEntry k (marginal k s v j) := by
  let b := (univ.filter (fun a : A => index k (insert (v,a) s) = j)).card
  have hb : b ≤ k := marginal_multiplicity hs v j
  have eq : marginal k s v j = (b : ℚ) - if index k s = j then 1 else 0 := by
    simp only [marginal,Pi.sub_apply,Finset.sum_apply,δ,sum_boole,b]
  rw [eq]
  split
  · exact ⟨(b : ℤ)-1,by push_cast; rfl,by rw [abs_le]; omega⟩
  exact ⟨b,by simp,by rw [abs_le]; omega⟩

theorem output_entry (hk : 0 < k) (i : Fin m) (j : Fin (dim V A k)) :
    SmallEntry 1 (output D M k i j) := by
  rw [output,Finset.sum_apply]
  by_cases h : ∃ a : A, index k {(D.read i,a)} = j
  · obtain ⟨a,rfl⟩ := h
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp only [Pi.smul_apply,smul_eq_mul,δ,↓reduceIte,mul_one]
      cases D.pick i a <;> cases M i <;> simp only [bit,↓reduceIte,Bool.false_eq_true,sub_zero,
        sub_self,zero_sub]
      all_goals first | exact SmallEntry.zero _ | exact SmallEntry.one (by decide : 0 < 1) | exact (SmallEntry.one (by decide : 0 < 1)).neg
    intro b _ ne
    have neq : index k {(D.read i,b)} ≠ index k {(D.read i,a)} := by
      intro eq
      rw [index,dite_eq_left (by rw [card_singleton]; omega),
        index,dite_eq_left (by rw [card_singleton]; omega)] at eq
      have q := congrArg Subtype.val ((Fintype.equivFin _).injective eq)
      apply ne
      simpa using q
    simp only [Pi.smul_apply,smul_eq_mul,δ,ite_eq_right neq,mul_zero]
  rw [sum_eq_zero]
  · exact SmallEntry.zero _
  intro a _
  simp [δ,show index k {(D.read i,a)} ≠ j from fun eq => h ⟨a,eq⟩]

end Query

end TriangleFree
