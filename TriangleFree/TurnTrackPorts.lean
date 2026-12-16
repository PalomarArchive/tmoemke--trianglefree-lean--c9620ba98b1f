-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnTrackPortsBase
public import TriangleFree.TurnPathPortsBase

@[expose] public section

/-! Any ordering of the two ports per site gives a terminal assignment.
A signed unmatched end of an edge occupies exactly one changed port. -/
namespace TriangleFree.Wiring.Track
open LocalTurn TurnPath Finset
variable {d k r l : ℕ} (D : Track d k r) {A : Fin d → Word 2} (P : D.Places A)
    (hk : 0 < k) (e : Fin l ≃ Fin d × Fin 2)

theorem exposed {i : Fin k} (a : ℤ)
    (unique : ∃! v, D.z v (D.index i) = a)
    (out : ∀ v, D.z v (D.index i) = a → D.index i ∈ D.leave v) :
    ∃! p, D.owner P hk (e p).1 (e p).2 = i ∧
      A (e p).1 (e p).2 ≠ (P (e p).1).nextWord (e p).2 ∧
      (P (e p).1).signal (D.z (e p).1) (e p).2 = (a : ℚ) := by
  obtain ⟨v,hv,one⟩ := unique
  have leave := out v hv
  refine ⟨e.symm (v,(P v).slot (D.index i)),?_,?_⟩
  · dsimp only
    rw [e.apply_symm_apply]
    dsimp only
    rw [D.owner_at P hk leave,(P v).bit_eq _ leave,(P v).next_at leave,(P v).at_slot leave,hv]
    exact ⟨rfl,(mem_filter.mp leave).2.1,rfl⟩
  rintro p ⟨own,ne,sign⟩
  obtain ⟨_,_,slot,eq⟩ := D.owner_spec P hk ne
  rw [own] at slot eq
  have same := one (e p).1 (by exact_mod_cast eq.symm.trans sign)
  apply e.injective
  rw [e.apply_symm_apply]
  exact (Prod.ext (rfl : (e p).1 = (e p).1) slot.symm :
      e p = ((e p).1,(P (e p).1).slot (D.index i))).trans
    (congrArg (fun u => (u,(P u).slot (D.index i))) same)

theorem port_data :
    PortData D.step D.C (fun p => A (e p).1 (e p).2) (fun p => (P (e p).1).nextWord (e p).2)
      (fun p => D.owner P hk (e p).1 (e p).2)
      (fun p => (P (e p).1).signal (D.z (e p).1) (e p).2) := by
  constructor
  · intro j ne
    obtain ⟨hc,out,_,eq⟩ := D.owner_spec P hk ne
    refine ⟨hc,?_⟩
    rw [eq]
    exact_mod_cast (D.good (e j).1).active _ (mem_filter.mp out).2.1
  · intro j eq
    have mag := (P (e j).1).magnitude (D.good (e j).1) (e j).2
    simpa [diff,eq] using mag
  · intro i hi first
    exact_mod_cast D.exposed P hk e (i := i) 1 (D.pos i hi)
      (fun _ z => (D.enter_iff hi z).mpr first)
  · intro i hi last
    exact_mod_cast D.exposed P hk e (i := i) (-1) (D.neg i hi)
      (fun _ z => (D.exit_iff hi z).mpr last)
  · intro j ne pos
    obtain ⟨hc,out,_,eq⟩ := D.owner_spec P hk ne
    exact (D.enter_iff (v := (e j).1) hc (by exact_mod_cast eq.symm.trans pos)).mp out
  · intro j ne neg
    obtain ⟨hc,out,_,eq⟩ := D.owner_spec P hk ne
    exact (D.exit_iff (v := (e j).1) hc (by exact_mod_cast eq.symm.trans neg)).mp out

end TriangleFree.Wiring.Track
