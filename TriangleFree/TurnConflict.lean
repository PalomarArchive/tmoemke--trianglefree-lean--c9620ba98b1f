-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnBase

@[expose] public section

namespace TriangleFree.Turn
open Finset
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α} {x y z : α} {r : Plan α}

theorem Uses.mono {D : Family α} (old : Uses P D r) (h : D ⊆ F) : Uses P F r :=
  ⟨old.pairs, fun u v w e => ⟨h (old.good u v w e).1,(old.good u v w e).2⟩⟩

theorem Uses.add (old : Uses P F r) (t : {x,y,z} ∈ F) (op : P x y ≠ P x z)
    (free : ∀ w, ¬r x y w) (other : ∀ w, ¬r x z w) :
    ∃ q, Uses P F q ∧ (∀ u v w, q u v w ↔ r u v w ∨ u = x ∧
      (v = y ∧ w = z ∨ v = z ∧ w = y)) := by
  let q : Plan α := fun u v w => r u v w ∨ u = x ∧ (v = y ∧ w = z ∨ v = z ∧ w = y)
  have ne : y ≠ z := fun eq => op (congrArg (P x) eq)
  refine ⟨q,⟨?_,?_⟩,fun _ _ _ => Iff.rfl⟩
  · intro u
    constructor
    · rintro a b (h|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
      · exact Or.inl ((old.pairs _).swap h)
      · exact Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
      · exact Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    · rintro a b (h|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
      · exact (old.pairs _).free h
      · exact ne
      · exact ne.symm
    · intro a b c h k
      have uniq := @Signs.Prescription.unique _ _ (old.pairs u) a b c
      unfold q at h k
      grind
  · rintro u v w (h|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
    · exact old.good _ _ _ h
    · exact ⟨t,op⟩
    · exact ⟨by rwa [pair_comm],op.symm⟩

theorem Bad.blocked (bad : Bad P F) (t : {x,y,z} ∈ F) (op : P x y ≠ P x z)
    (old : Uses P (F.erase {x,y,z}) r) (done : ∀ B ∈ F.erase {x,y,z}, Hits r B) :
    (∃ w, r x y w) ∨ ∃ w, r x z w := by
  by_contra! no
  obtain ⟨q,hq,h⟩ := (old.mono (erase_subset _ _)).add t op no.1 no.2
  apply bad.fail
  refine ⟨q,hq,fun A ha => ?_⟩
  by_cases eq : A = {x,y,z}
  · exact ⟨x,y,z,eq,(h _ _ _).mpr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩)⟩
  obtain ⟨u,v,w,e,l⟩ := done A (mem_erase.mpr ⟨eq,ha⟩)
  exact ⟨_,_,_,e,(h _ _ _).mpr (.inl l)⟩

theorem Bad.conflict (bad : Bad P F) (t : {x,y,z} ∈ F) (op : P x y ≠ P x z) :
    (∃ w, w ≠ z ∧ {x,y,w} ∈ F ∧ P x y ≠ P x w) ∨
    ∃ w, w ≠ y ∧ {x,z,w} ∈ F ∧ P x z ≠ P x w := by
  obtain ⟨r,old,done⟩ := bad.less _ (erase_ssubset t)
  rcases bad.blocked t op old done with ⟨w,h⟩|⟨w,h⟩
  · obtain ⟨e,g⟩ := old.good _ _ _ h
    obtain ⟨ne,mem⟩ := mem_erase.mp e
    exact .inl ⟨w,by rintro rfl; exact ne rfl,mem,g⟩
  · obtain ⟨e,g⟩ := old.good _ _ _ h
    obtain ⟨ne,mem⟩ := mem_erase.mp e
    exact .inr ⟨w,by rintro rfl; exact ne (by rw [pair_comm]),mem,g⟩

end TriangleFree.Turn
