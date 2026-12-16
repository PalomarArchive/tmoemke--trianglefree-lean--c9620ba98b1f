-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnFourHall

@[expose] public section

/-! Distinct centers give disjoint turns. In particular every required
family supported on at most four vertices admits such a cover. -/
namespace TriangleFree.Turn
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α}

theorem Proper.subcubic (h : Proper P F)
    (sparse : ∀ x ∈ F.biUnion id, ((F.biUnion id).filter (Edge F x)).card ≤ 3) :
    Cover P F := by
  obtain ⟨c,inj,hit⟩ := h.center_injection sparse
  let r : Plan α := fun x y z => ∃ A : F, c A = x ∧ A.val = {x,y,z} ∧ P x y ≠ P x z
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · intro x
    constructor
    · rintro y z ⟨A,a,e,op⟩
      exact ⟨A,a,by rw [pair_comm z y]; exact e,op.symm⟩
    · rintro y z ⟨A,_,_,op⟩ eq
      exact op (congrArg (P x) eq)
    · rintro y z w ⟨A,a,e,_⟩ ⟨B,b,f,_⟩
      have eq := inj (a.trans b.symm)
      subst B
      obtain ⟨_,xz,yz⟩ := h.triple (show {x,y,z} ∈ F from e ▸ A.property)
      have mem : z ∈ ({x,y,w} : Finset α) := by rw [← f,e]; simp
      simpa [xz.symm,yz.symm] using mem
  · rintro x y z ⟨A,_,e,op⟩
    exact ⟨e ▸ A.property,op⟩
  · intro A hA
    obtain ⟨_,y,z,e,op⟩ := mem_filter.mp (hit ⟨A,hA⟩)
    exact ⟨_,y,z,e,⟨A,hA⟩,rfl,e,op⟩

theorem Proper.small_cover (h : Proper P F) (size : (F.biUnion id).card ≤ 4) :
    Cover P F := by
  apply h.subcubic
  intro x hx
  have sub : (F.biUnion id).filter (Edge F x) ⊆ (F.biUnion id).erase x := by
    intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨e.1.symm,m⟩
  have le := card_le_card sub
  rw [card_erase_of_mem hx] at le
  omega

theorem Bad.four (bad : Bad P F) (size : (F.biUnion id).card = 4)
    (_high : ∀ x ∈ F.biUnion id, 3 ≤ ((F.biUnion id).filter (Edge F x)).card) : False :=
  bad.fail (bad.toProper.small_cover size.le)

end TriangleFree.Turn
