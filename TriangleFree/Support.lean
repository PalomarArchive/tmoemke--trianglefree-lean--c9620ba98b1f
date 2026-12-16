-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Binary

@[expose] public section

/-! A finite replacement for the facet argument of Section 3.6. -/
namespace TriangleFree
variable {m : ℕ} {S : Finset (Word m)} {M : Word m} {y : Vec m}

def ties (S : Finset (Word m)) (M : Word m) (w : Vec m) : Finset (Word m) :=
  S.filter (fun N => value w N = value w M)

theorem mem_ties (S : Finset (Word m)) (M N : Word m) (w : Vec m) :
    N ∈ ties S M w ↔ N ∈ S ∧ value w N = value w M := Finset.mem_filter

/-- All known tight rows have a witness of strict slack among the maximizers. -/
def Rich (S : Finset (Word m)) (M : Word m) (rows : Vec m → Prop) (w : Vec m) : Prop :=
  ∀ a, rows a → ∃ N ∈ ties S M w, dot a (diff M N) < 0

def Supports (S : Finset (Word m)) (M : Word m) (y : Vec m) : Prop :=
  ∀ w, Best S w M → dot w y ≤ 0

theorem dot_shift (w a z : Vec m) (t : ℚ) :
    dot (fun i => w i - t * a i) z = dot w z - t * dot a z := by
  simp only [dot, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Subtract a multiple of a tight row. The largest possible shift along it
preserves the original ties and creates at least one new tie. -/
theorem grow {w a : Vec m} (hw : Best S w M) (sep : 0 < dot w y)
    (hy : dot a y ≤ 0)
    (slack : ∃ Z ∈ S, dot a (diff M Z) < 0)
    (validS : ∀ Z ∈ S, dot a (diff M Z) ≤ 0)
    (tight : ∀ Z ∈ ties S M w, 0 ≤ dot a (diff M Z)) :
    ∃ u, Best S u M ∧ 0 < dot u y ∧ ties S M w ⊂ ties S M u := by
  let T := S.filter fun Z => dot a (diff M Z) < 0
  let ratio := fun Z => dot w (diff M Z) / dot a (diff M Z)
  obtain ⟨Z, hz, hz'⟩ := slack
  obtain ⟨B, hb, least⟩ := T.exists_min_image ratio ⟨Z, Finset.mem_filter.mpr ⟨hz,hz'⟩⟩
  obtain ⟨hbS, neg⟩ := Finset.mem_filter.mp hb
  let t := ratio B
  have t0 : 0 ≤ t := by
    apply div_nonneg_of_nonpos _ neg.le
    rw [dot_diff]
    exact sub_nonpos.mpr (hw.2 B hbS)
  let u := fun i => w i - t * a i
  have hu (N : Word m) : value u N - value u M =
      dot w (diff M N) - t * dot a (diff M N) := by
    unfold u
    rw [← dot_diff, dot_shift]
  have best : Best S u M := by
    refine ⟨hw.1, fun N hN => sub_nonpos.mp ?_⟩
    rw [hu, sub_nonpos]
    by_cases hn : dot a (diff M N) < 0
    · exact (le_div_iff_of_neg hn).mp (least N (Finset.mem_filter.mpr ⟨hN, hn⟩))
    · exact le_trans (by rw [dot_diff]; exact sub_nonpos.mpr (hw.2 N hN))
        (mul_nonneg t0 (le_of_not_gt hn))
  refine ⟨u, best, ?_, ?_, ?_⟩
  · dsimp [u]
    rw [dot_shift]
    have := mul_nonpos_of_nonneg_of_nonpos t0 hy
    linarith
  · intro N hN
    obtain ⟨hs, he⟩ := (mem_ties _ _ _ _).mp hN
    refine (mem_ties _ _ _ _).mpr ⟨hs, le_antisymm (best.2 N hs) (sub_nonneg.mp ?_)⟩
    rw [hu, dot_diff, he, sub_self, zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos t0 (validS N hs))
  · intro h
    have hbu : B ∈ ties S M u := by
      refine (mem_ties _ _ _ _).mpr ⟨hbS, sub_eq_zero.mp ?_⟩
      rw [hu]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ neg.ne).symm
    exact neg.not_ge (tight B (h hbu))

/-- The row assumptions only refer to the current projected direction. -/
theorem supports_of_rich {rows : Vec m → Prop}
    (valid : ∀ a, rows a → dot a y ≤ 0 ∧ (∀ Z ∈ S, dot a (diff M Z) ≤ 0) ∧ ∃ N ∈ S, dot a (diff M N) < 0)
    (bound : ∀ w, Best S w M → Rich S M rows w → dot w y ≤ 0) :
    Supports S M y := by
  classical
  intro w hw
  by_contra! h
  let bad := S.powerset.filter fun T => ∃ u, Best S u M ∧ 0 < dot u y ∧ T = ties S M u
  have inside (u : Vec m) (hu : Best S u M) (hs : 0 < dot u y) : ties S M u ∈ bad :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), u, hu, hs, rfl⟩
  obtain ⟨T, ht, maxT⟩ := bad.exists_max_image Finset.card ⟨_, inside w hw h⟩
  obtain ⟨u, hu, hs, rfl⟩ := (Finset.mem_filter.mp ht).2
  apply hs.not_ge
  apply bound u hu
  intro a ha
  by_contra! tight
  obtain ⟨hd, hval, slack⟩ := valid a ha
  obtain ⟨u', hu', hs', inc⟩ := grow hu hs hd slack hval tight
  exact (Finset.card_lt_card inc).not_ge (maxT _ (inside _ hu' hs'))

end TriangleFree
