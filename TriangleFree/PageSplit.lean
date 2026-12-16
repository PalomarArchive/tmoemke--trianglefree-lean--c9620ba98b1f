-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.PageReserve

@[expose] public section

/-! Exchanging at a deleted vertex against the opposite pair of deletions. -/
namespace TriangleFree.Forest.Model
variable {n m : ℕ} {G : Graph n m} {β : Type}
  {i j k : Fin n} {x y : Word m × β} (P : Model G β)

theorem exchange_deleted (ex : P.EvenExchange) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (hx : P.Valid (del {i}) x) (hy : P.Valid (del {j,k}) y) :
    P.Output x y (del {i}) (del {j,k}) 0 (del {i,j,k}) ∨
    P.Output x y (del {i}) (del {j,k}) (slot i + slot j) (del {k} + slot i + slot j) ∨
    P.Output x y (del {i}) (del {j,k}) (slot i + slot k) (del {j} + slot i + slot k) := by
  rcases ex (i := i) (pairable_del _) (pairable_del _) (by norm_num [del,hi,hj]) hx hy
    with ⟨_,o⟩ | ⟨l,hl,h,_⟩ | ⟨l,h,o⟩
  · left
    rw [del_single,del_two hk] at o ⊢
    rw [del_three hi hj hk]
    convert o using 1 <;> (funext v; simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply]; ring)
  · have := del_nonneg {j,k} l
    simp [del,hl] at h
    split at h <;> norm_num at h
  · right
    have cases : l = j ∨ l = k := by
      by_contra! hne
      simp [del,hne.1,hne.2] at h
      split at h <;> norm_num at h
    rcases cases with rfl | rfl
    · left
      rw [del_single,del_two hk] at o ⊢
      rw [del_single]
      convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)
    · right
      rw [del_single,del_two hk] at o ⊢
      rw [del_single]
      convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)

theorem exchange_fork (ex : P.EvenExchange) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (hx : P.Valid (del {i} + slot j + slot k) x) (hy : P.Valid (del {j,k}) y) :
    P.Output x y (del {i} + slot j + slot k) (del {j,k}) (slot j + slot k) (del {i,j,k}) ∨
    P.Output x y (del {i} + slot j + slot k) (del {j,k}) (del {j} + slot i + slot k) (del {k} + slot i + slot j) ∨
    P.Output x y (del {i} + slot j + slot k) (del {j,k}) (del {k} + slot i + slot j) (del {j} + slot i + slot k) := by
  have hp : Pairable (del {i} + slot j + slot k) := by
    rw [add_assoc]
    exact (pairable_del _).more j k
  rcases ex (i := i) hp (pairable_del _) (by norm_num [del,slot,hi,hj]) hx hy
    with ⟨_,o⟩ | ⟨l,hl,h,_⟩ | ⟨l,h,o⟩
  · left
    rw [del_single,del_two hk] at o ⊢
    rw [del_three hi hj hk]
    convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)
  · by_cases eq : l = j
    · subst l
      norm_num [del,slot,hl,hk] at h
    · by_cases eq' : l = k
      · subst l
        norm_num [del,slot,hl,eq] at h
      · simp [del,slot,hl,eq,eq'] at h
  · right
    have cases : l = j ∨ l = k := by
      by_contra! hne
      simp [del,slot,hne.1,hne.2] at h
      split at h <;> norm_num at h
    rcases cases with rfl | rfl
    · left
      rw [del_single,del_two hk] at o ⊢
      rw [del_single,del_single]
      convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)
    · right
      rw [del_single,del_two hk] at o ⊢
      rw [del_single,del_single]
      convert o using 1 <;> (funext v; simp only [Pi.add_apply, Pi.sub_apply]; ring)

end TriangleFree.Forest.Model
