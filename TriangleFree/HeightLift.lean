-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HeightRegular
public import TriangleFree.DoublePrepare
public import TriangleFree.Freeze

@[expose] public section

/-!
Preservation for one contraction. The old exceptional centers may
intersect the trace. Only their untouched members need to remain
exceptional, and the newly formed center is exceptional outright.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ}
    {L : Layout (Port n m)} {E : Finset (Finset (Port n m))}

namespace Round

variable (T : L.Round k) {A : Assignment n m} {c : Port n m → Bool}

theorem freeRegular_next (pos : 0 < k) (gate : T.AtGates) (last : T.Last (directions A c))
    (cert : T.Certified A S G c) (reg : L.FreeRegular S G E) :
    (T.next pos).FreeRegular (T.dom A S) (T.score A S G) (insert T.fresh E) := by
  intro y var wire sum
  have stay (g) (hg : g ∈ T.untouched) (he : g ∉ E) : ∑ p ∈ g, y p = 0 := by
    refine sum g ((T.mem_next pos).mpr (.inr hg)) ?_
    have ne : g ≠ T.fresh := by
      obtain ⟨p,hp⟩ := L.present g (T.mem_untouched.mp hg).1
      exact fun eq => Finset.disjoint_left.mp (T.fresh_apart hg) (eq ▸ hp) hp
    exact fun h => he ((Finset.mem_insert.mp h).resolve_left ne)
  obtain ⟨x,lift,part⟩ := T.lift_changes A S G gate var
  obtain ⟨w,cent,unused,off,parity⟩ := T.prepare_open wire stay part
  obtain ⟨z,even,ext,par⟩ := T.correct_free last cert reg (Sum.elim x w) (T.amounts y)
    lift cent unused off parity
  apply Lifted.even T (x := fun p => z (.inl p)) _ (fun p => even (.inl p))
  refine ⟨fun p hp => (ext (.inl p) hp).trans (part.1 p hp),?_⟩
  intro i p q hl hr
  refine ⟨?_,(part.2 i p q hl hr).2⟩
  have h := par i
  rw [hl,hr,amounts,T.group_real hl,Finset.sum_singleton] at h
  exact h

end Round

theorem FreeRegular.congr {H : Table n m ℝ} (reg : L.FreeRegular S G E)
    (eq : ∀ v, ∀ X ∈ S v, G v X = H v X) : L.FreeRegular S H E :=
  fun x var => reg x (var.of_congr fun v X hx => (eq v X hx).symm)

theorem FreeRegular.shift {p : Port n m → ℝ} (reg : L.FreeRegular S G E) (legal : L.Legal p)
    (free : ∀ g ∈ L.groups, g ∈ E → ∀ a ∈ g, p a = 0) : L.FreeRegular S (shift G p) E := by
  intro x var wire sum
  have cancel : price p x = 0 := by
    obtain ⟨σ,s,c,h⟩ := legal
    have zero : price σ x = 0 := by
      simpa [price] using balanced_price L.inv 0 σ s x wire
    unfold price at zero ⊢
    simp only [h,mul_add,Finset.sum_add_distrib,zero,zero_add,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g hg => ?_
    simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,← Finset.sum_mul,← Int.cast_sum]
    by_cases he : g ∈ E
    · obtain ⟨a,ha⟩ := L.present g hg
      have hh := h a
      rw [free g hg he a ha,Finset.sum_eq_single_of_mem g hg,ite_eq_left ha] at hh
      · have hz := s a
        rw [L.fixed g hg a ha] at hz
        rw [show c g = 0 by linarith,mul_zero]
      exact fun j hj ne => ite_eq_right (fun aj => Finset.disjoint_left.mp (L.apart j hj g hg ne) aj ha)
    rw [sum g hg he,Int.cast_zero,zero_mul]
  have u := var.undo
  rw [cancel,sub_zero] at u
  exact reg x u wire sum

end TriangleFree.Search.Layout
