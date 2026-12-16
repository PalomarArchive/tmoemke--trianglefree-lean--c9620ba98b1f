-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Turns

@[expose] public section

/-!
The local price step in the search for a laminar dual. A positive obstruction
at any word is detected by one turn. We stop at a prescribed cap or at
the first new tie and characterize the maximizers in the open interval.
-/
namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}
  {X Y : Word m} {i j : Fin m} {p : Prices 𝕂 m} {s t : 𝕂}

def rate (p : Prices 𝕂 m) (X : Word m) (i : Fin m) : 𝕂 := p i * directionSign X i

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem value_changes (p : Prices 𝕂 m) (X Y : Word m) :
    pay p Y - pay p X = ∑ i ∈ Changes X Y, rate p X i := by
  unfold pay Changes
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hx : X i <;> cases hy : Y i <;> simp [rate, directionSign, asScalar, hx]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem value_flip (p : Prices 𝕂 m) (X : Word m) (hne : i ≠ j) :
    pay p (flip X i j) - pay p X = rate p X i + rate p X j := by
  have he : Changes X (flip X i j) = {i,j} := by
    ext k
    by_cases h : k = i ∨ k = j
    · simp [flip, h]
    simp [flip, h]
  rw [value_changes, he]
  simp [hne]

theorem Paired.sum_nonpos {R : Fin m → Fin m → Prop} {A : Finset (Fin m)}
    (pair : Paired R A) {r : Prices 𝕂 m} (hn : ∀ i j, R i j → r i + r j ≤ 0) :
    ∑ i ∈ A, r i ≤ 0 := by
  induction pair with
  | empty => simp
  | @add i j B ne hi hj edge _ ih =>
    rw [Finset.sum_insert (by simp [ne, hi]), Finset.sum_insert hj, ← add_assoc]
    exact add_nonpos (hn _ _ edge) ih

/-- It suffices to test nonpositive price derivatives on individual turns. -/
theorem turn_rates (h : Exchange S F) (hx : MaxWord S F X) (p : Prices 𝕂 m) :
    (∀ i j, Turn S F X i j → rate p X i + rate p X j ≤ 0) ↔
      (∀ Y, MaxWord S F Y → pay p Y ≤ pay p X) := by
  constructor
  · intro hn Y hy
    rw [← sub_nonpos, value_changes]
    exact (tight_turn_decomposition h hx hy).sum_nonpos hn
  · intro hn i j ht
    rw [← value_flip _ _ ht.1, sub_nonpos]
    exact hn _ ht.2

theorem improving_turn (h : Exchange S F) (hx : MaxWord S F X) (hy : MaxWord S F Y)
    (hi : pay p X < pay p Y) :
    ∃ i j, Turn S F X i j ∧ 0 < rate p X i + rate p X j := by
  by_contra ht
  apply hi.not_ge
  refine (turn_rates h hx p).mp ?_ Y hy
  exact fun i j he => le_of_not_gt fun hpos => ht ⟨i,j,he,hpos⟩

def motion (F : Word m → 𝕂) (p : Prices 𝕂 m) (t : 𝕂) (X : Word m) : 𝕂 :=
  F X + t * pay p X

theorem exchange_motion (h : Exchange S F) (p : Prices 𝕂 m) (t : 𝕂) :
    Exchange S (motion F p t) := by
  have he : motion F p t = adjust F (fun i => t * p i) := by
    funext X
    simp [motion, adjust, pay, Finset.mul_sum, mul_assoc]
  rw [he]
  exact exchange_adjust h _

omit [IsStrictOrderedRing 𝕂] in
theorem neutral_tight (hx : MaxWord S F X) (hy : MaxWord S F Y)
    (he : pay p Y = pay p X) (ht : MaxWord S (motion F p t) X) :
    MaxWord S (motion F p t) Y := by
  have hxy := le_antisymm (hx.2 Y hy.1) (hy.2 X hx.1)
  exact ⟨hy.1, fun Z hz => (ht.2 Z hz).trans (by simp [motion, hxy, he])⟩

omit [IsStrictOrderedRing 𝕂] in
theorem neutral_turn (hx : MaxWord S F X) (turn : Turn S F X i j)
    (hr : rate p X i + rate p X j = 0) (ht : MaxWord S (motion F p t) X) :
    Turn S (motion F p t) X i j :=
  ⟨turn.1, neutral_tight hx turn.2 (sub_eq_zero.mp ((value_flip p X turn.1).trans hr)) ht⟩

omit [IsStrictOrderedRing 𝕂] in
theorem zero_witness (hx : MaxWord S F X)
    (neutral : X i = true → ∃ j, Turn S F X i j ∧ rate p X i + rate p X j = 0)
    (ht : MaxWord S (motion F p t) X) :
    ∃ Y, MaxWord S (motion F p t) Y ∧ Y i = false := by
  cases hi : X i with
  | false => exact ⟨X, ht, hi⟩
  | true =>
    obtain ⟨j, ht', hr⟩ := neutral hi
    exact ⟨_, (neutral_turn hx ht' hr ht).2, by simp [flip, hi]⟩

theorem max_motion_segment (hx : MaxWord S F X) (ht : MaxWord S (motion F p t) X)
    (hs : 0 ≤ s) (hst : s ≤ t) : MaxWord S (motion F p s) X := by
  refine ⟨hx.1, fun Y hy => ?_⟩
  have he := ht.2 Y hy
  unfold motion at he ⊢
  rcases le_total (pay p Y) (pay p X) with h | h
  · linarith [hx.2 Y hy, mul_le_mul_of_nonneg_left h hs]
  · linarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

/-- On the open segment the tight family is exactly the original tight
family restricted to words of the same velocity as X. -/
theorem max_motion_interior (hx : MaxWord S F X) (ht : MaxWord S (motion F p t) X)
    (hs : 0 < s) (hst : s < t) (Y : Word m) :
    MaxWord S (motion F p s) Y ↔ MaxWord S F Y ∧ pay p Y = pay p X := by
  refine ⟨fun hy => ?_, fun h => neutral_tight hx h.1 h.2
    (max_motion_segment hx ht hs.le hst.le)⟩
  have hu := hy.2 X hx.1
  have hv := ht.2 Y hy.1
  unfold motion at hu hv
  have he : pay p Y = pay p X := by
    rcases lt_trichotomy (pay p Y) (pay p X) with h | h | h
    · linarith [hx.2 Y hy.1, mul_lt_mul_of_pos_left h hs]
    · exact h
    · linarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr h)]
  rw [he] at hu
  exact ⟨⟨hy.1, fun Z hz => (hx.2 Z hz).trans (by linarith)⟩, he⟩

/-- Either the cap is reached or a faster word ties for the first time.
This finite table argument uses no exchange assumption. -/
theorem first_tie (hx : MaxWord S F X)
    (hn : ∀ Y, MaxWord S F Y → pay p Y ≤ pay p X)
    {cap : 𝕂} (hc : 0 < cap) :
    ∃ t, 0 < t ∧ t ≤ cap ∧ MaxWord S (motion F p t) X ∧
      (t = cap ∨ ∃ Y, MaxWord S (motion F p t) Y ∧ pay p X < pay p Y) := by
  by_cases he : MaxWord S (motion F p cap) X
  · exact ⟨cap, hc, le_rfl, he, Or.inl rfl⟩
  let A := S.filter fun Y => pay p X < pay p Y
  let time (Y : Word m) := (F X - F Y) / (pay p Y - pay p X)
  have hsoon : ∃ Z ∈ A, time Z < cap := by
    by_contra h
    apply he
    refine ⟨hx.1, fun Z hz => ?_⟩
    unfold motion
    by_cases hz' : pay p X < pay p Z
    · have hle : cap ≤ time Z := le_of_not_gt (fun hl =>
        h ⟨Z, Finset.mem_filter.mpr ⟨hz,hz'⟩, hl⟩)
      linarith [(le_div_iff₀ (sub_pos.mpr hz')).mp hle]
    exact add_le_add (hx.2 Z hz) (mul_le_mul_of_nonneg_left (le_of_not_gt hz') hc.le)
  obtain ⟨Z, hz, hzc⟩ := hsoon
  obtain ⟨Y, hy, minY⟩ := A.exists_min_image time ⟨Z,hz⟩
  obtain ⟨hys, hyv⟩ := Finset.mem_filter.mp hy
  have hlt : F Y < F X := by
    by_contra h
    exact hyv.not_ge (hn Y ⟨hys, fun U hu => (hx.2 U hu).trans (le_of_not_gt h)⟩)
  have hpos : 0 < time Y := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hyv)
  have ht : MaxWord S (motion F p (time Y)) X := by
    refine ⟨hx.1, fun U hu => ?_⟩
    unfold motion
    by_cases hv : pay p X < pay p U
    · have hle := minY U (Finset.mem_filter.mpr ⟨hu, hv⟩)
      linarith [(le_div_iff₀ (sub_pos.mpr hv)).mp hle]
    exact add_le_add (hx.2 U hu) (mul_le_mul_of_nonneg_left (le_of_not_gt hv) hpos.le)
  refine ⟨time Y, hpos, (minY Z hz).trans hzc.le, ht, Or.inr ⟨Y, ?_, hyv⟩⟩
  have eq : time Y * (pay p Y - pay p X) = F X - F Y :=
    div_mul_cancel₀ _ (sub_pos.mpr hyv).ne'
  exact ⟨hys, fun U hu => (ht.2 U hu).trans (by unfold motion; linarith)⟩

/-- The gate can move a positive distance up to the cap or a new turn.
This also gives the entire maximizing family between events. -/
theorem first_price_event (h : Exchange S F) (hx : MaxWord S F X)
    (hn : ∀ i j, Turn S F X i j → rate p X i + rate p X j ≤ 0)
    {cap : 𝕂} (hc : 0 < cap) :
    ∃ t, 0 < t ∧ t ≤ cap ∧
      (∀ s, 0 ≤ s → s ≤ t → MaxWord S (motion F p s) X) ∧
      (∀ s, 0 < s → s < t → ∀ Y, MaxWord S (motion F p s) Y ↔
        MaxWord S F Y ∧ pay p Y = pay p X) ∧
      (t = cap ∨ ∃ i j, Turn S (motion F p t) X i j ∧ ¬ Turn S F X i j ∧
        0 < rate p X i + rate p X j) := by
  obtain ⟨t, hpos, hcap, ht, hend⟩ := first_tie hx ((turn_rates h hx p).mp hn) hc
  refine ⟨t,hpos,hcap,fun _ => max_motion_segment hx ht,
    fun _ => max_motion_interior hx ht, hend.imp_right ?_⟩
  rintro ⟨Y, hy, hv⟩
  obtain ⟨i,j,hij,hr⟩ := improving_turn (exchange_motion h p t) ht hy hv
  exact ⟨i,j,hij,fun ht' => hr.not_ge (hn i j ht'),hr⟩

end TriangleFree
