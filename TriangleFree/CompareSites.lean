-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectGraph

@[expose] public section

/-! The two slots at either end of a book keep only their parity.
All other positions retain their individual bits. -/
namespace TriangleFree.Forest.Tag
open Finset
variable {n : ℕ}

theorem units_pair (A : Word (n+n)) (i : Fin n) :
    units (Fin.append id id) A i =
      (A (Fin.castAdd n i)).toNat + (A (Fin.natAdd n i)).toNat := by
  rw [units,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,id_eq,sum_ite_eq',mem_univ,ite_true]

theorem slots_ne (i j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd n j :=
  ne_of_lt (show i.val < n + j.val from i.isLt.trans_le (Nat.le_add_right _ _))

def bookSite (i : Fin n) : ParitySite (n+n) :=
  ⟨Fin.castAdd n i, Fin.natAdd n i, slots_ne i i, false⟩

noncomputable def bookProject (u v : Fin n) (h : u ≠ v) : List (ParitySite (n+n)) :=
  let _ := h
  [bookSite u, bookSite v]

variable {u v : Fin n} {h : u ≠ v} {A B : Word (n+n)}

private theorem slots_apart {i j : Fin n} (ne : i ≠ j) : (bookSite i).Apart (bookSite j) :=
  ⟨fun e => ne (Fin.castAdd_inj.mp e), slots_ne i j, (slots_ne j i).symm,
    fun e => ne ((Fin.natAdd_inj n).mp e)⟩

private theorem slot_parity (i : Fin n) (hi : i = u ∨ i = v) :
    (ParitySites.project (bookProject u v h) A (Fin.castAdd n i) =
      ParitySites.project (bookProject u v h) B (Fin.castAdd n i) ∧
     ParitySites.project (bookProject u v h) A (Fin.natAdd n i) =
      ParitySites.project (bookProject u v h) B (Fin.natAdd n i)) ↔
    Even (units (Fin.append id id) A i + units (Fin.append id id) B i) := by
  have pair : (bookProject u v h).Pairwise ParitySite.Apart := by
    simp [bookProject,slots_apart h]
  have mem : bookSite i ∈ bookProject u v h := by rcases hi with rfl|rfl <;> simp [bookProject]
  have mark (X : Word (n+n)) := ParitySites.simultaneous pair X _ mem
  change (ParitySites.project _ A (bookSite i).i = ParitySites.project _ B (bookSite i).i ∧
    ParitySites.project _ A (bookSite i).j = ParitySites.project _ B (bookSite i).j) ↔ _
  rw [(mark A).1,(mark B).1,(mark A).2,(mark B).2,units_pair,units_pair,Nat.even_iff]
  simp only [bookSite,Bool.false_xor,and_true]
  cases A (Fin.castAdd n i) <;> cases A (Fin.natAdd n i) <;>
    cases B (Fin.castAdd n i) <;> cases B (Fin.natAdd n i) <;> decide

private theorem slot_outside (i : Fin n) (hu : i ≠ u) (hv : i ≠ v) :
    (ParitySites.project (bookProject u v h) A (Fin.castAdd n i) =
      ParitySites.project (bookProject u v h) B (Fin.castAdd n i) ∧
     ParitySites.project (bookProject u v h) A (Fin.natAdd n i) =
      ParitySites.project (bookProject u v h) B (Fin.natAdd n i)) ↔
    A (Fin.castAdd n i) = B (Fin.castAdd n i) ∧ A (Fin.natAdd n i) = B (Fin.natAdd n i) := by
  have away : ∀ s ∈ bookProject u v h, (bookSite i).Apart s := by
    simp [bookProject,slots_apart hu,slots_apart hv]
  have left := ParitySites.outside (fun s hs => ⟨(away s hs).1,(away s hs).2.1⟩)
  have right := ParitySites.outside (fun s hs => (away s hs).2.2)
  change (ParitySites.project _ A (bookSite i).i = ParitySites.project _ B (bookSite i).i ∧
    ParitySites.project _ A (bookSite i).j = ParitySites.project _ B (bookSite i).j) ↔ _
  rw [left,left,right,right]
  rfl

theorem book_eq :
    ParitySites.project (bookProject u v h) A = ParitySites.project (bookProject u v h) B ↔
    Even (units (Fin.append id id) A u + units (Fin.append id id) B u) ∧
    Even (units (Fin.append id id) A v + units (Fin.append id id) B v) ∧
    ∀ i, i ≠ u → i ≠ v →
      A (Fin.castAdd n i) = B (Fin.castAdd n i) ∧ A (Fin.natAdd n i) = B (Fin.natAdd n i) := by
  constructor
  · intro eq
    refine ⟨(slot_parity (h := h) u (.inl rfl)).mp ?_,
      (slot_parity (h := h) v (.inr rfl)).mp ?_,fun i hu hv =>
      (slot_outside (h := h) i hu hv).mp ?_⟩ <;> exact ⟨congrFun eq _,congrFun eq _⟩
  rintro ⟨eu,ev,away⟩
  have both (i : Fin n) :
      ParitySites.project (bookProject u v h) A (Fin.castAdd n i) =
        ParitySites.project (bookProject u v h) B (Fin.castAdd n i) ∧
      ParitySites.project (bookProject u v h) A (Fin.natAdd n i) =
        ParitySites.project (bookProject u v h) B (Fin.natAdd n i) := by
    by_cases hu : i = u
    · subst i
      exact (slot_parity u (.inl rfl)).mpr eu
    by_cases hv : i = v
    · subst i
      exact (slot_parity v (.inr rfl)).mpr ev
    exact (slot_outside i hu hv).mpr (away i hu hv)
  funext k
  exact Fin.addCases (fun i => (both i).1) (fun i => (both i).2) k

end TriangleFree.Forest.Tag
