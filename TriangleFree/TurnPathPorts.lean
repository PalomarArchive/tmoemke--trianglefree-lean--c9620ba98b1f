-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPathPortsBase

@[expose] public section

/-! The terminal labels, trail ends and signs are fixed simultaneously.
In particular the sign at the receiving gate is the negative of the
physical signal, including when a closed component is present. -/
namespace TriangleFree.TurnPath.PortData
open Finset Trails
variable {k l : ℕ} {S : Fin k → Fin k → Prop} {C : Finset (Fin k)}
    {A B : Word l} {owner : Fin l → Fin k} {signal : Fin l → ℚ}

theorem EndsAt.contribution {s : Fin l → Fin k} {h : Fin k} {a b : Fin l}
    (ends : EndsAt A B s signal h a b) (off : ∀ j, A j = B j → signal j = 0)
    (j : Fin l) :
    (if s j = h then -signal j else 0) = ((below {j} {b} - below {j} {a} : ℤ) : ℚ) := by
  by_cases hit : s j = h ∧ A j ≠ B j
  · rw [ite_eq_left hit.1]
    obtain ⟨eq,ab⟩ := (ends.exact_ends j).mp hit
    obtain ⟨sa,sb⟩ := ends.signs ab
    rcases eq with rfl|rfl
    · simp [sa,below,ab.symm]
    simp [sb,below,ab]
  have zero : below {j} {b} - below {j} {a} = 0 := by
    by_cases same : a = b
    · rw [same,sub_self]
    have ja : a ≠ j := fun eq => hit ((ends.exact_ends _).mpr ⟨.inl eq.symm,same⟩)
    have jb : b ≠ j := fun eq => hit ((ends.exact_ends _).mpr ⟨.inr eq.symm,same⟩)
    simp [below,ja,jb]
  rw [zero,Int.cast_zero]
  split
  next eq => rw [off j (of_not_not fun ne => hit ⟨eq,ne⟩),neg_zero]
  rfl

theorem ports (data : PortData S C A B owner signal) (pos : 0 < l) (partialS : Partial S)
    (stable : ∀ i j, S i j → i ∈ C ∧ j ∈ C) :
    let I := C.image (tag S)
    let s := tag S ∘ owner
    ∃ f g : Fin k → Fin l,
      (∀ h ∈ I, ∀ j, (s j = h ∧ A j ≠ B j) ↔ (j = f h ∨ j = g h) ∧ f h ≠ g h) ∧
        ∀ j, -signal j = (net f g I {j} : ℚ) := by
  let I := C.image (tag S)
  let s := tag S ∘ owner
  have one (h : Fin k) : ∃ a b, h ∈ I → EndsAt A B s signal h a b := by
    by_cases mem : h ∈ I
    · obtain ⟨a,b,ends⟩ := data.ends_at pos partialS stable h mem
      exact ⟨a,b,fun _ => ends⟩
    exact ⟨⟨0,pos⟩,⟨0,pos⟩,fun bad => (mem bad).elim⟩
  choose f g ends using one
  refine ⟨f,g,fun h hh => (ends h hh).exact_ends,fun j => ?_⟩
  have pay : (∑ h ∈ I, if s j = h then -signal j else 0) = (net f g I {j} : ℚ) := by
    rw [net,Int.cast_sum]
    exact sum_congr rfl fun h hh => (ends h hh).contribution data.off j
  rw [← pay,sum_ite_eq]
  split
  · rfl
  next miss =>
    have equal : A j = B j :=
      of_not_not fun ne => miss (mem_image_of_mem _ (data.active j ne).1)
    rw [data.off _ equal,neg_zero]

end TriangleFree.TurnPath.PortData
