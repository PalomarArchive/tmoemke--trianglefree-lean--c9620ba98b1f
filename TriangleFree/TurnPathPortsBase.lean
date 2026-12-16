-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPathSumNet

@[expose] public section

/-! An incoming change has signal +1 at the physical site and starts
a directed trail at the gate. An outgoing change ends it. Each open
component therefore has two distinct exposed ports. -/
namespace TriangleFree.TurnPath
open Finset
variable {k l : ℕ} {S : Fin k → Fin k → Prop} {C : Finset (Fin k)}
    {A B : Word l} {owner : Fin l → Fin k} {signal : Fin l → ℚ}

structure PortData (S : Fin k → Fin k → Prop) (C : Finset (Fin k)) (A B : Word l)
    (owner : Fin l → Fin k) (signal : Fin l → ℚ) : Prop where
  active : ∀ j, A j ≠ B j → owner j ∈ C ∧ (signal j = 1 ∨ signal j = -1)
  off : ∀ j, A j = B j → signal j = 0
  start : ∀ i ∈ C, Start S i → ∃! j, owner j = i ∧ A j ≠ B j ∧ signal j = 1
  finish : ∀ i ∈ C, Finish S i → ∃! j, owner j = i ∧ A j ≠ B j ∧ signal j = -1
  pos : ∀ j, A j ≠ B j → signal j = 1 → Start S (owner j)
  neg : ∀ j, A j ≠ B j → signal j = -1 → Finish S (owner j)

theorem mem_of_tag (stable : ∀ i j, S i j → i ∈ C ∧ j ∈ C)
    (i : Fin k) (hi : tag S i ∈ C.image (tag S)) : i ∈ C := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp hi
  have within : ∀ a b, Relation.EqvGen S a b → (a ∈ C ↔ b ∈ C) := by
    intro a b p
    induction p with
    | rel a b h => exact iff_of_true (stable _ _ h).1 (stable _ _ h).2
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q
  exact (within j i ((tag_eq S _ _).mp eq)).mp hj

namespace PortData
variable (data : PortData S C A B owner signal)

structure EndsAt (A B : Word l) (s : Fin l → Fin k) (signal : Fin l → ℚ)
    (h : Fin k) (a b : Fin l) : Prop where
  exact_ends : ∀ j, (s j = h ∧ A j ≠ B j) ↔ (j = a ∨ j = b) ∧ a ≠ b
  signs : a ≠ b → signal a = 1 ∧ signal b = -1

include data in
theorem ends_at (pos : 0 < l) (partialS : Partial S)
    (stable : ∀ i j, S i j → i ∈ C ∧ j ∈ C)
    (h : Fin k) (hh : h ∈ C.image (tag S)) :
    ∃ a b, EndsAt A B (tag S ∘ owner) signal h a b := by
  rcases partialS.ends h with ⟨none,empty⟩ | ⟨⟨u,⟨hu,first⟩,uf⟩,⟨v,⟨hv,last⟩,vl⟩⟩
  · refine ⟨⟨0,pos⟩,⟨0,pos⟩,fun j => ⟨?_,fun bad => (bad.2 rfl).elim⟩,fun ne => (ne rfl).elim⟩
    rintro ⟨eq,ne⟩
    rcases (data.active j ne).2 with p|n
    · exact (none _ eq (data.pos j ne p)).elim
    exact (empty _ eq (data.neg j ne n)).elim
  have cu := mem_of_tag stable u (by rw [hu]; exact hh)
  have cv := mem_of_tag stable v (by rw [hv]; exact hh)
  obtain ⟨a,⟨oa,ca,sa⟩,ua⟩ := data.start u cu first
  obtain ⟨b,⟨ob,cb,sb⟩,ub⟩ := data.finish v cv last
  have ab : a ≠ b := by rintro rfl; linarith only [sa,sb]
  refine ⟨a,b,fun j => ⟨?_,?_⟩,fun _ => ⟨sa,sb⟩⟩
  · rintro ⟨eq,changeAt⟩
    refine ⟨?_,ab⟩
    rcases (data.active j changeAt).2 with p|n
    · exact .inl (ua j ⟨uf _ ⟨eq,data.pos j changeAt p⟩,changeAt,p⟩)
    exact .inr (ub j ⟨vl _ ⟨eq,data.neg j changeAt n⟩,changeAt,n⟩)
  rintro ⟨rfl|rfl,_⟩
  · exact ⟨(congrArg (tag S) oa).trans hu,ca⟩
  exact ⟨(congrArg (tag S) ob).trans hv,cb⟩

end PortData
end TriangleFree.TurnPath
