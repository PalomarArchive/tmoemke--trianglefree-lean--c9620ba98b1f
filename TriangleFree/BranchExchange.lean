-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchBase

@[expose] public section

/-! The two exchanges used in the deletion argument. Every slot outside
the named terminals has the same reservation in both solutions. -/
namespace TriangleFree.Forest
open Finset
variable {n : ℕ} {U : Finset (Fin n)} {i j k : Fin n}

theorem erase_slots (hi : i ∈ U) :
    del (U.erase i) = del U - (slot i + slot i) := by
  rw [eq_sub_iff_add_eq,← del_insert_slot (notMem_erase i U),insert_erase hi]

theorem holes_pairable (hi : i ∈ U) (hj : j ∈ U) : Pairable (holes U i j) := by
  by_cases ne : i = j
  · subst j
    rw [holes,← erase_slots hi]
    exact pairable_del _
  have j' : j ∈ U.erase i := mem_erase.mpr ⟨Ne.symm ne,hj⟩
  have eq : holes U i j = del ((U.erase i).erase j) + (slot i + slot j) := by
    rw [holes,erase_slots j',erase_slots hi]
    funext v
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [eq]
  exact (pairable_del _).more i j

namespace Model
variable {m : ℕ} {G : Graph n m} {β : Type}
  {x y : Word m × β} (P : Model G β)

/-- Exchange a reserved slot of k against two released slots, which
may both be at the same vertex. -/
theorem exchange_outer (ev : P.EvenExchange) (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U)
    (ki : k ≠ i) (kj : k ≠ j)
    (hx : P.Valid (holes U i j) x) (hy : P.Valid (del (U.erase k)) y) :
    P.Output x y (holes U i j) (del (U.erase k)) (holes (U.erase k) i j) (del U) ∨
    P.Output x y (holes U i j) (del (U.erase k)) (holes U i k) (holes U j k) ∨
    P.Output x y (holes U i j) (del (U.erase k)) (holes U j k) (holes U i k) := by
  have lt : del (U.erase k) k < holes U i j k := by
    norm_num [del,holes,slot,hk,ki,kj]
  rcases ev (holes_pairable hi hj) (pairable_del _) lt hx hy with
    ⟨_,out⟩ | ⟨v,ne,h,_⟩ | ⟨v,h,out⟩
  · left
    unfold holes at out ⊢
    rw [erase_slots hk] at out ⊢
    convert out using 1 <;> (funext v; simp only [Pi.add_apply,Pi.sub_apply]; ring)
  · rw [erase_slots hk,holes,Pi.sub_apply,Pi.sub_apply] at h
    have := add_nonneg (slot_nonneg i v) (slot_nonneg j v)
    simp only [Pi.add_apply] at h
    rw [show slot k v = 0 by simp [slot,ne]] at h
    linarith
  · have cases : v = i ∨ v = j := by
      by_contra! hne
      rw [erase_slots hk,holes,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.add_apply] at h
      rw [show slot i v = 0 by simp [slot,hne.1],show slot j v = 0 by simp [slot,hne.2]] at h
      linarith [slot_nonneg k v]
    right
    unfold holes at out ⊢
    rw [erase_slots hk] at out ⊢
    rcases cases with rfl | rfl
    · right
      convert out using 1 <;> (funext z; simp only [Pi.add_apply,Pi.sub_apply]; ring)
    · left
      convert out using 1 <;> (funext z; simp only [Pi.add_apply,Pi.sub_apply]; ring)

/-- Exchange the two deleted leaves against a solution using both
leaves. The only alternative to separating the leaves is a pair of
solutions with one slot available at each. -/
theorem exchange_inner (ev : P.EvenExchange) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (hx : P.Valid (del U) x) (hy : P.Valid (del ((U.erase i).erase j)) y) :
    P.Output x y (del U) (del ((U.erase i).erase j)) (del (U.erase i)) (del (U.erase j)) ∨
    P.Output x y (del U) (del ((U.erase i).erase j)) (holes U i j) (holes U i j) := by
  have j' : j ∈ U.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  have lt : del ((U.erase i).erase j) i < del U i := by norm_num [del,hi]
  rcases ev (pairable_del _) (pairable_del _) lt hx hy with
    ⟨_,out⟩ | ⟨v,vi,h,out⟩ | ⟨v,h,_⟩
  · left
    rw [erase_slots j',erase_slots hi] at out ⊢
    rw [erase_slots hj]
    convert out using 1; (funext v; simp only [Pi.add_apply,Pi.sub_apply]; ring)
  · have vj : v = j := by
      by_contra vj
      simp [del,vi,vj] at h
    subst v
    right
    unfold holes
    rw [erase_slots j',erase_slots hi] at out ⊢
    convert out using 1; (funext v; simp only [Pi.add_apply,Pi.sub_apply]; ring)
  · rw [erase_slots j',erase_slots hi] at h
    simp only [Pi.sub_apply,Pi.add_apply] at h
    linarith [slot_nonneg i v,slot_nonneg j v]

end Model
end TriangleFree.Forest
