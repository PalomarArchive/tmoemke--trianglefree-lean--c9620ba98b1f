-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Charge
public import TriangleFree.ManyHit
public import TriangleFree.FirstPaid

@[expose] public section

/-!
A hit after contracting the first row repairs at least two wires.
The conclusion is on the original ports and includes the prices,
the fee, and complementary slackness on the new row.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G K : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} {π σ : Port n m → ℝ} {fee : ℝ}

theorem priced_perturb (F : Table n m ℚ) (d π : Port n m → ℝ) :
    priced (perturb F d) ∅ π 0 = perturb F (d + π) := by
  funext v X
  simp [priced,perturb,priceScore,add_mul,Finset.sum_add_distrib,add_assoc]

namespace FirstCycle

variable (B : FirstCycle W S G D)

/-- The lifted assignment may have exterior disagreements left.
All disagreements of the first cycle have been removed. -/
structure Augmented (K : Table n m ℝ) (ρ : Port n m → ℝ) (fee : ℝ)
    (Y : Assignment n m) : Prop where
  skew : ∀ p, ρ (W.rev p) = -ρ p
  positive : 0 < fee
  peak : ∀ v, MaxWord (S v) (priced K {B.C.markSet B.word} ρ (fun _ => fee) v) (Y v)
  one : ∃ t ∈ B.C.markSet B.word, readTest Y t = 1 ∧
    ∀ u ∈ B.C.markSet B.word, u ≠ t → readTest Y u = 0
  subset : faults W Y ⊆ D

variable {B} {Y : Assignment n m}

theorem Augmented.saved (h : B.Augmented K π fee Y) :
    (faults W Y).card + 2 ≤ (faults W B.word).card := by
  rw [B.count]
  exact Nat.add_le_add_right (Finset.card_le_card h.subset) _

def Augmented.terminal (r : B.Augmented K π fee Y) (done : Agrees W Y) : Terminal W S K where
  rows := {B.C.markSet B.word}
  visible := B.C.visible B.word
  history := B.C.first_history B.word B.same B.single
  adjustment := π
  skew := r.skew
  charge _ := fee
  positive _ _ := r.positive.le
  assignment := Y
  agrees := done
  one _ h := by rw [Finset.mem_singleton] at h; subst_vars; exact r.one
  localMax := r.peak

variable (B)

/-- A hit on another disagreement repairs at least two wires. -/
structure Repaired (K : Table n m ℝ) (ρ : Port n m → ℝ) (fee : ℝ)
    (Y : Assignment n m) : Prop extends B.Augmented K ρ fee Y where
  strict : faults W Y ⊂ D
  two_saved : (faults W Y).card + 4 ≤ (faults W B.word).card

theorem repair_paid (eq : priced K ∅ π 0 = G)
    (anti : ∀ p, π (W.rev p) = -π p) (ex : ∀ v, Exchange (S v) (K v))
    (paid : B.Paid σ fee)
    (clear : ¬B.crossing (B.adjusted σ fee)) (hit : B.hit (B.adjusted σ fee)) :
    ∃ Y, B.Repaired K (π + σ) fee Y := by
  obtain ⟨U,hu,marks,rest,z,off,hz,ok⟩ :=
    B.many_hit _ (B.adjusted_exchange σ fee) paid.keep clear hit
  have lift := B.C.first_paid_lift B.word B.same S K π σ fee paid.frozen
  rw [eq] at lift
  obtain ⟨Y,hy,proj,sub⟩ := lift B.start.peak B.turns paid.keep B.single paid.pos ex U hu
    marks (D.erase z) fun a out bad =>
      Finset.mem_erase.mpr ⟨fun h => ok (h ▸ bad),rest a out bad⟩
  have le : faults W Y ⊆ D := fun _ h => (Finset.mem_erase.mp (sub h)).2
  have no : z ∉ faults W Y := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
  refine ⟨Y,⟨fun p => by simp only [Pi.add_apply,anti,paid.skew,neg_add],paid.pos,hy,
    B.C.first_one B.word B.same Y (by rw [proj]; exact marks),le⟩,⟨le,fun h => no (h hz)⟩,?_⟩
  have bad := (mem_faults _ _ _).mp ((B.outside_faults _ off).mpr hz)
  have ne : z ≠ W.rev z := fun e => bad (by rw [← e])
  have pair : ({z,W.rev z} : Finset (Port n m)) ⊆ D := by
    refine Finset.insert_subset_iff.mpr ⟨hz,Finset.singleton_subset_iff.mpr ?_⟩
    exact (B.outside_faults _ (B.outside_mate off)).mp
      (reverse_fault.mpr ((B.outside_faults _ off).mpr hz))
  have sub' : faults W Y ⊆ D \ {z,W.rev z} := by
    intro x h
    refine Finset.mem_sdiff.mpr ⟨le h,?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact no h
    · exact no (reverse_fault.mp h)
  have card := Finset.card_sdiff_add_card_eq_card pair
  rw [Finset.card_pair ne] at card
  have := Finset.card_le_card sub'
  rw [B.count]
  omega

end FirstCycle
end TriangleFree.Search
