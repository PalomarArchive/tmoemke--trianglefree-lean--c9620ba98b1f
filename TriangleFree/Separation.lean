-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Module.Pi
public import TriangleFree.Splitting

@[expose] public section

/-! Rational separation by elimination. We carry the invariant on a row
and its right-hand side instead of tracking a vector of multipliers. -/
namespace TriangleFree
namespace Separation
variable {m : ℕ}

abbrev Row (m : ℕ) := Vec m × ℚ

def cancel (i : Fin m) (a b : Row m) : Row m :=
  (fun j => b.1 i * a.1 j + (-a.1 i) * b.1 j, b.1 i * a.2 + (-a.1 i) * b.2)

/-- A finite collection of one-dimensional bounds is consistent if
each lower bound is at most each upper bound. -/
theorem between {ι : Type} (S : Finset ι) (c d : ι → ℚ)
    (zero : ∀ a ∈ S, c a = 0 → 0 ≤ d a)
    (pair : ∀ a ∈ S, ∀ b ∈ S, c a < 0 → 0 < c b → c a * d b ≤ d a * c b) :
    ∃ t : ℚ, ∀ a ∈ S, t * c a ≤ d a := by
  let L := S.filter fun a => c a < 0
  let U := S.filter fun a => 0 < c a
  by_cases h : L.Nonempty
  · obtain ⟨a, ha, best⟩ := L.exists_max_image (fun x => d x / c x) h
    obtain ⟨ha', neg⟩ := Finset.mem_filter.mp ha
    refine ⟨d a / c a, fun b hb => ?_⟩
    rcases lt_trichotomy (c b) 0 with lt | eq | gt
    · exact (div_le_iff_of_neg lt).mp (best b (Finset.mem_filter.mpr ⟨hb, lt⟩))
    · rw [eq, mul_zero]; exact zero b hb eq
    · rw [div_mul_eq_mul_div, div_le_iff_of_neg neg, mul_comm (d b)]
      exact pair a ha' b hb neg gt
  · have hn (a) (ha : a ∈ S) : 0 ≤ c a :=
      le_of_not_gt fun lt => h ⟨a, Finset.mem_filter.mpr ⟨ha,lt⟩⟩
    by_cases h' : U.Nonempty
    · obtain ⟨a, _, best⟩ := U.exists_min_image (fun x => d x / c x) h'
      refine ⟨d a / c a, fun b hb => ?_⟩
      rcases (hn b hb).eq_or_lt with eq | gt
      · rw [← eq, mul_zero]; exact zero b hb eq.symm
      · exact (le_div_iff₀ gt).mp (best b (Finset.mem_filter.mpr ⟨hb, gt⟩))
    · refine ⟨0, fun a ha => ?_⟩
      rw [zero_mul]
      exact zero a ha (le_antisymm (le_of_not_gt fun gt =>
        h' ⟨a, Finset.mem_filter.mpr ⟨ha,gt⟩⟩) (hn a ha))

/-- The invariant P is inherited by every row created by elimination.
Its only required consequence concerns rows with zero left-hand side. -/
theorem feasible (P : Row m → Prop)
    (base : ∀ a, P a → a.1 = 0 → 0 ≤ a.2)
    (preserve : ∀ i a b, P a → P b → a.1 i < 0 → 0 < b.1 i → P (cancel i a b))
    (J : Finset (Fin m)) (S : Finset (Row m))
    (ok : ∀ a ∈ S, P a ∧ ∀ j ∉ J, a.1 j = 0) :
    ∃ w, ∀ a ∈ S, dot w a.1 ≤ a.2 := by
  classical
  induction J using Finset.induction_on generalizing S with
  | empty =>
    refine ⟨0, fun a ha => ?_⟩
    simpa [dot] using base a (ok a ha).1 (funext fun j => (ok a ha).2 j (by simp))
  | @insert i J hi ih =>
    let Z := S.filter fun a => a.1 i = 0
    let L := S.filter fun a => a.1 i < 0
    let U := S.filter fun a => 0 < a.1 i
    let R := Z ∪ (L ×ˢ U).image (fun p => cancel i p.1 p.2)
    have sub : ∀ a ∈ R, P a ∧ ∀ j ∉ J, a.1 j = 0 := by
      intro a ha
      rcases Finset.mem_union.mp ha with hz | hp
      · obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hz
        refine ⟨(ok a mem).1, fun j hj => ?_⟩
        by_cases e : j = i
        · exact e.symm ▸ eq
        · exact (ok a mem).2 j (by simp [e,hj])
      · obtain ⟨⟨b,c⟩, hbc, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hb,hc⟩ := Finset.mem_product.mp hbc
        obtain ⟨mb,neg⟩ := Finset.mem_filter.mp hb
        obtain ⟨mc,pos⟩ := Finset.mem_filter.mp hc
        refine ⟨preserve i b c (ok b mb).1 (ok c mc).1 neg pos, fun j hj => ?_⟩
        by_cases e : j = i
        · subst j; simp [cancel, mul_comm]
        · have out : j ∉ insert i J := by simp [e,hj]
          simp [cancel, (ok b mb).2 j out, (ok c mc).2 j out]
    obtain ⟨w, hw⟩ := ih R sub
    have pair (a) (ha : a ∈ S) (b) (hb : b ∈ S) (neg : a.1 i < 0) (pos : 0 < b.1 i) :
        a.1 i * (b.2 - dot w b.1) ≤ (a.2 - dot w a.1) * b.1 i := by
      have h := hw (cancel i a b) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨ha,neg⟩, Finset.mem_filter.mpr ⟨hb,pos⟩⟩, rfl⟩))
      have e : dot w (cancel i a b).1 = b.1 i * dot w a.1 + (-a.1 i) * dot w b.1 := by
        simp only [cancel, dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        simp only [mul_left_comm]
      rw [e] at h
      unfold cancel at h
      dsimp only at h
      linarith
    obtain ⟨t, ht⟩ := between S (fun a => a.1 i) (fun a => a.2 - dot w a.1)
      (fun a ha eq => sub_nonneg.mpr (hw a (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ha,eq⟩)))) pair
    refine ⟨fun j => w j + if j = i then t else 0, fun a ha => ?_⟩
    simpa [dot, add_mul, Finset.sum_add_distrib, ite_mul, add_comm] using
      (le_sub_iff_add_le.mp (ht a ha))

end Separation
variable {m : ℕ} {S : Finset (Word m)} {M : Word m} {y : Vec m}

theorem inCone_closed (S : Finset (Word m)) (M : Word m) : ClosedCone (InCone S M) where
  zero := ⟨0, fun _ _ => le_rfl, by funext i; simp [mix]⟩
  add := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    refine ⟨s + t, fun N hN => add_nonneg (hs N hN) (ht N hN), ?_⟩
    funext i
    simp [mix, add_mul, Finset.sum_add_distrib]
  scale := by
    rintro c _ hc ⟨t, ht, rfl⟩
    refine ⟨c • t, fun N hN => mul_nonneg hc (ht N hN), ?_⟩
    funext i
    simp [mix, Finset.mul_sum, mul_assoc]

theorem diff_mem (M : Word m) {N : Word m} (hN : N ∈ S) : InCone S M (diff M N) := by
  refine ⟨fun Z => if Z = N then 1 else 0, ?_, ?_⟩
  · intro Z _
    dsimp only
    split <;> norm_num
  · funext i
    simp [mix, hN]

/-- Separate y from the rational cone by solving the inequalities on the
objective w. For each derived row (a,b), the vector a - b y remains in
the cone. Thus a contradiction row would already prove membership. -/
theorem cone_of_supports (hM : M ∈ S) (h : Supports S M y) : InCone S M y := by
  classical
  by_contra outside
  let P : Separation.Row m → Prop := fun a => InCone S M (a.1 - a.2 • y)
  have hc := inCone_closed S M
  have base : ∀ a, P a → a.1 = 0 → 0 ≤ a.2 := by
    intro a ha hz
    by_contra! neg
    have pos := neg_pos.mpr neg
    have e : InCone S M ((-a.2) • y) := by
      simpa [P, hz, neg_smul] using ha
    apply outside
    simpa [smul_smul, neg.ne] using hc.scale _ _ (inv_nonneg.mpr pos.le) e
  have preserve : ∀ i a b, P a → P b → a.1 i < 0 → 0 < b.1 i →
      P (Separation.cancel i a b) := by
    intro i a b ha hb hn hp
    have eq : (Separation.cancel i a b).1 - (Separation.cancel i a b).2 • y =
        b.1 i • (a.1 - a.2 • y) + (-a.1 i) • (b.1 - b.2 • y) := by
      funext j
      simp only [Separation.cancel, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    unfold P
    rw [eq]
    exact hc.add _ _ (hc.scale _ _ hp.le ha) (hc.scale _ _ (neg_nonneg.mpr hn.le) hb)
  let A : Finset (Separation.Row m) := insert (-y, -1) (S.image fun N => (diff M N, 0))
  have ok : ∀ a ∈ A, P a ∧ ∀ j ∉ Finset.univ, a.1 j = 0 := by
    intro a ha
    refine ⟨?_, by simp⟩
    rcases Finset.mem_insert.mp ha with rfl | hm
    · simpa [P] using hc.zero
    · obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hm
      simpa [P] using diff_mem M hN
  obtain ⟨w, hw⟩ := Separation.feasible P base preserve _ A ok
  have best : Best S w M := by
    refine ⟨hM, fun N hN => ?_⟩
    have e : dot w (diff M N) ≤ 0 := hw (diff M N, 0)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hN))
    rwa [dot_diff, sub_nonpos] at e
  have bad : dot w (-y) ≤ -1 := hw (-y,-1) (Finset.mem_insert_self _ _)
  have eq : dot w (-y) = -dot w y := by simp [dot]
  linarith [h w best]

end TriangleFree
