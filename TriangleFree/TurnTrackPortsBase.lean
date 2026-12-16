-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnTrackStep

@[expose] public section

/-! Each changed port keeps the identity of its exiting edge. Only
unused ports need a default owner. The same choice works for every
subcollection of trails. -/
namespace TriangleFree.Wiring.Track
open LocalTurn TurnPath Finset
open scoped Classical
variable {d k r : ℕ} (D : Track d k r) {A : Fin d → Word 2} (P : D.Places A)
    (hk : 0 < k) {i : Fin k} {v : Fin d} {j : Fin 2}

noncomputable def unindex (a : Fin r) : Fin k :=
  Function.extend D.index id (fun _ => ⟨0,hk⟩) a

theorem unindex_index (i : Fin k) : D.unindex hk (D.index i) = i :=
  D.inj.extend_apply id (fun _ => ⟨0,hk⟩) i

theorem slot_owners (v : Fin d) :
    ∃ s : Fin 2 → Fin k, ∀ i ∈ D.leave v, s ((P v).slot i) = D.unindex hk i := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact (P v).slotTags (D.unindex hk)

noncomputable def owner (v : Fin d) : Fin 2 → Fin k := (D.slot_owners P hk v).choose

theorem owner_at (leave : D.index i ∈ D.leave v) :
    D.owner P hk v ((P v).slot (D.index i)) = i :=
  ((D.slot_owners P hk v).choose_spec _ leave).trans (D.unindex_index hk i)

theorem owner_spec (ne : A v j ≠ (P v).nextWord j) :
    let a := D.owner P hk v j
    a ∈ D.C ∧ D.index a ∈ D.leave v ∧ (P v).slot (D.index a) = j ∧
      (P v).signal (D.z v) j = (D.z v (D.index a) : ℚ) := by
  have used : j ∈ (P v).used := by
    by_contra miss
    exact ne (by rw [Placement.nextWord,ite_eq_right miss])
  obtain ⟨a,ha,rfl⟩ := mem_image.mp used
  obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_filter.mp ha).1
  subst a
  dsimp only
  rw [D.owner_at P hk ha]
  exact ⟨D.changes v i hi (mem_filter.mp ha).2.1,ha,rfl,(P v).at_slot ha⟩

theorem hybrid_load (labels : D.Labels A) (J : Finset (Fin k)) (v : Fin d) :
    (∑ j, bit (blend (A v) (P v).nextWord (tag D.step ∘ D.owner P hk v) J j)) =
      ∑ i ∈ D.edges, bit (if tag D.step i ∈ J then D.Y v (D.index i) else D.X v (D.index i)) := by
  let t := tag D.step ∘ D.unindex hk
  have pair (a) (ha : a ∈ D.group) (ne : D.X v a ≠ D.Y v a) (hb : D.turn v a ∈ D.group) :
      t (D.turn v a) = t a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,eq⟩ := mem_image.mp hb
    simp only [t,Function.comp_apply,← eq,D.unindex_index]
    exact (D.tag_pair hi hj ne eq.symm).symm
  have matchSlot (a) (ha : a ∈ D.leave v) :
      (tag D.step ∘ D.owner P hk v) ((P v).slot a) = t a :=
    congrArg (tag D.step) ((D.slot_owners P hk v).choose_spec a ha)
  rw [(P v).hybrid (D.good v) (labels v) t _ pair matchSlot J,group,sum_image D.inj.injOn]
  simp only [blend,t,Function.comp_apply,D.unindex_index]

end TriangleFree.Wiring.Track
