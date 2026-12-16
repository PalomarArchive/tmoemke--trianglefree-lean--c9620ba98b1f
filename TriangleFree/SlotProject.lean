-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CompareTerminal

@[expose] public section

/-! A projected book has a live parity port and an erased port at each
of its two hubs. Every other slot keeps its original label. -/
namespace TriangleFree.Forest.Model
open Tag
variable {n m : ℕ}

def firstPort (i : Fin n) : Fin (n+n) := Fin.castAdd n i

def secondPort (i : Fin n) : Fin (n+n) := Fin.natAdd n i

private theorem apart_ports {i j : Fin n} (ne : i ≠ j) : (bookSite i).Apart (bookSite j) :=
  ⟨fun e => ne (Fin.castAdd_inj.mp e), slots_ne i j, (slots_ne j i).symm,
    fun e => ne ((Fin.natAdd_inj n).mp e)⟩

variable (G : Graph n m)

theorem project_hub (e : Fin m) (A : Word (n+n)) {i : Fin n}
    (hi : i = (G.edge e).1 ∨ i = (G.edge e).2) :
    let B := ParitySites.project (projectAt G e) A
    B (secondPort i) = false ∧ Even ((B (firstPort i)).toNat + Tag.units (Fin.append id id) A i) := by
  have pair : (projectAt G e).Pairwise ParitySite.Apart := by
    simp [projectAt,bookProject,apart_ports (G.ordered e).ne]
  have mem : bookSite i ∈ projectAt G e := by
    rcases hi with rfl|rfl <;> simp [projectAt,bookProject]
  have mark := ParitySites.simultaneous pair A _ mem
  refine ⟨mark.2,?_⟩
  change Even ((ParitySites.project (projectAt G e) A (bookSite i).i).toNat + _)
  rw [mark.1,units_pair,Nat.even_iff]
  simp only [bookSite,Bool.false_xor]
  cases A (Fin.castAdd n i) <;> cases A (Fin.natAdd n i) <;> decide

theorem project_off (e : Fin m) (A : Word (n+n)) {i : Fin n}
    (hu : i ≠ (G.edge e).1) (hv : i ≠ (G.edge e).2) :
    let B := ParitySites.project (projectAt G e) A
    B (firstPort i) = A (firstPort i) ∧ B (secondPort i) = A (secondPort i) := by
  have away : ∀ s ∈ projectAt G e, (bookSite i).Apart s := by
    simp [projectAt,bookProject,apart_ports hu,apart_ports hv]
  exact ⟨ParitySites.outside (fun s hs => ⟨(away s hs).1,(away s hs).2.1⟩) A,
    ParitySites.outside (fun s hs => (away s hs).2.2) A⟩

variable {G} {β : Type} (P : Model G β)

theorem boundary_ports {T : Finset (Fin n)} {e : Fin m} {Z : Pick G} {Y : Word (n+n)}
    (bd : P.Boundary T e (projectAt G e) Z Y) (i : Fin n) :
    if i = (G.edge e).1 ∨ i = (G.edge e).2 then
      Y (secondPort i) = false ∧ Even ((Y (firstPort i)).toNat + pieceCount G T e Z i)
    else Tag.units (Fin.append id id) Y i = pieceCount G T e Z i := by
  obtain ⟨_,A,eq,rfl⟩ := bd
  rw [eq]
  split
  · exact project_hub G e A ‹_›
  · rename_i h
    obtain ⟨left,right⟩ := project_off G e A (fun x => h (.inl x)) (fun x => h (.inr x))
    simp only [firstPort,secondPort] at left right
    rw [units_pair,units_pair,left,right]

end TriangleFree.Forest.Model
