-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Binary

@[expose] public section

/-! Section 2. A normalized LP and at most one feasibility query per coordinate. -/
namespace TriangleFree
variable {m : ℕ} {S : Finset (Word m)} {M : Word m} {K : Vec m → Prop}
  {w : Vec m} {v : ℚ}

/-- K is the projection of the homogenized constraints, before normalization. -/
def Exact (S : Finset (Word m)) (M : Word m) (K : Vec m → Prop) : Prop :=
  ∀ y, K y ↔ InCone S M y

def Upper (M : Word m) (K : Vec m → Prop) (w : Vec m) (v : ℚ) : Prop :=
  ∀ y, K y → dot (sign M) y = 1 → dot w y ≤ v

def OnFace (M : Word m) (K : Vec m → Prop) (w : Vec m) (v : ℚ) (y : Vec m) : Prop :=
  K y ∧ dot (sign M) y = 1 ∧ dot w y = v

def ZeroFeasible (M : Word m) (K : Vec m → Prop) (w : Vec m) (v : ℚ)
    (Z : Finset (Fin m)) : Prop :=
  ∃ y, OnFace M K w v y ∧ ∀ i ∈ Z, y i = 0

/-- Only the oracle and the list of indices are computational inputs. -/
def scan (ask : Finset (Fin m) → Bool) : List (Fin m) → Finset (Fin m) → Finset (Fin m)
  | [], Z => Z
  | i :: is, Z => scan ask is (if ask (insert i Z) then insert i Z else Z)

def flipOutside (M : Word m) (Z : Finset (Fin m)) : Word m :=
  fun i => if i ∈ Z then M i else !(M i)

def recover (M : Word m) (ask : Finset (Fin m) → Bool) : Word m :=
  flipOutside M (scan ask (List.finRange m) ∅)

/-- A rejected zero remains impossible after all subsequent restrictions. -/
theorem scan_spec {P : Finset (Fin m) → Prop} {ask : Finset (Fin m) → Bool}
    (ok : ∀ Z, ask Z = true ↔ P Z) (down : ∀ A B, A ⊆ B → P B → P A)
    (xs : List (Fin m)) (Z : Finset (Fin m)) (hz : P Z) :
    Z ⊆ scan ask xs Z ∧ P (scan ask xs Z) ∧
      ∀ i ∈ xs, P (insert i (scan ask xs Z)) → i ∈ scan ask xs Z := by
  induction xs generalizing Z with
  | nil => simp [scan, hz]
  | cons i xs ih =>
    rw [scan]
    split
    next hi =>
      obtain ⟨hsub, hP, hmax⟩ := ih _ ((ok _).mp hi)
      refine ⟨(Finset.subset_insert _ _).trans hsub, hP, ?_⟩
      intro j hj hp
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hsub (Finset.mem_insert_self _ _)
      · exact hmax j hj hp
    next hi =>
      obtain ⟨hsub, hP, hmax⟩ := ih Z hz
      refine ⟨hsub, hP, ?_⟩
      intro j hj hp
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (hi ((ok _).mpr (down _ _ (Finset.insert_subset_insert _ hsub) hp))).elim
      · exact hmax j hj hp

theorem upper_diff (exactK : Exact S M K) (bound : Upper M K w v)
    (N : Word m) (hN : N ∈ S) :
    dot w (diff M N) ≤ v * dist M N := by
  by_cases he : M = N
  · subst N
    rw [dot_diff, (dist_zero_iff M M).mpr rfl]
    simp
  have h := bound _ ((exactK _).mpr (ray_mem M hN)) (mass_ray he)
  rwa [dot_ray, div_le_iff₀ (dist_pos he)] at h

theorem best_of_upper (hM : M ∈ S) (exactK : Exact S M K) (bound : Upper M K w v)
    (hv : v ≤ 0) : Best S w M := by
  refine ⟨hM, fun N hN => ?_⟩
  have h := upper_diff exactK bound N hN
  rw [dot_diff] at h
  exact sub_nonpos.mp (h.trans (mul_nonpos_of_nonpos_of_nonneg hv (by positivity)))

theorem best_of_empty (hM : M ∈ S) (exactK : Exact S M K)
    (empty : ¬ ∃ y, K y ∧ dot (sign M) y = 1) (w : Vec m) : Best S w M := by
  apply best_of_upper hM exactK (v := 0) _ le_rfl
  exact fun y hy h => (empty ⟨y, hy, h⟩).elim

/-- A zero in a nonnegative sum of binary directions persists in each active term. -/
theorem active_zero {t : Word m → ℚ} (ht : ∀ N ∈ S, 0 ≤ t N) {N : Word m}
    (hN : N ∈ S) (hp : 0 < t N) {i : Fin m} (hz : mix S M t i = 0) :
    M i = N i := by
  have he : ∑ Z ∈ S, t Z * (sign M i * diff M Z i) = 0 := by
    rw [← mul_zero (sign M i), ← hz]
    unfold mix
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hn : ∀ Z ∈ S, 0 ≤ t Z * (sign M i * diff M Z i) := by
    intro Z hZ
    rw [sign_diff]
    exact mul_nonneg (ht Z hZ) (by split <;> simp)
  have he' := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he N hN
  by_contra h
  simp [sign_diff, h, hp.ne'] at he'

/-- Some contributing true direction attains the optimum and respects every zero. -/
theorem face_atom (exactK : Exact S M K) (bound : Upper M K w v)
    {y : Vec m} (face : OnFace M K w v y) :
    ∃ N ∈ S, M ≠ N ∧ OnFace M K w v (ray M N) ∧ ∀ i, y i = 0 → M i = N i := by
  obtain ⟨hy, hmass, hval⟩ := face
  obtain ⟨t, ht, rfl⟩ := (exactK _).mp hy
  rw [dot_mix] at hmass hval
  simp only [mass_diff] at hmass
  have hex : ∃ N ∈ S, 0 < t N * (dist M N : ℚ) := by
    by_contra! h
    have := Finset.sum_nonpos h
    linarith
  obtain ⟨N, hN, hp⟩ := hex
  have htN : 0 < t N := pos_of_mul_pos_left hp (by positivity)
  have hd : M ≠ N := by
    intro e
    rw [(dist_zero_iff M N).mpr e] at hp
    simp at hp
  have hsum : ∑ Z ∈ S, t Z * (v * dist M Z - dot w (diff M Z)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hval]
    rw [sub_eq_zero]
    calc
      _ = v * ∑ Z ∈ S, t Z * (dist M Z : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = _ := by rw [hmass, mul_one]
  have hn : ∀ Z ∈ S, 0 ≤ t Z * (v * dist M Z - dot w (diff M Z)) :=
    fun Z hZ => mul_nonneg (ht Z hZ) (sub_nonneg.mpr (upper_diff exactK bound Z hZ))
  have eq := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hsum N hN
  refine ⟨N, hN, hd, ⟨(exactK _).mpr (ray_mem M hN), mass_ray hd, ?_⟩,
    fun _ hz => active_zero ht hN htN hz⟩
  rw [dot_ray, div_eq_iff (dist_pos hd).ne']
  exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left htN.ne')).symm

theorem step_of_ray (exactK : Exact S M K) (bound : Upper M K w v) (hv : 0 < v)
    {N : Word m} (hN : N ∈ S) (hd : M ≠ N) (face : OnFace M K w v (ray M N)) :
    Step S w M N := by
  have he := face.2.2
  rw [dot_ray, div_eq_iff (dist_pos hd).ne', dot_diff] at he
  refine ⟨hN, sub_pos.mp (he.symm ▸ mul_pos hv (dist_pos hd) : 0 < value w N - value w M),
    fun Z hZ => ?_⟩
  have h := upper_diff exactK bound Z hZ
  rw [dot_diff] at h
  rw [he, mul_right_comm v]
  exact mul_le_mul_of_nonneg_right h (dist_pos hd).le

/-- Even when the first LP returns a fractional optimum, one scan recovers
a genuine binary point of globally maximum gain per changed coordinate. -/
theorem recover_step (exactK : Exact S M K) (bound : Upper M K w v)
    (att : ∃ y, OnFace M K w v y) (hv : 0 < v)
    {ask : Finset (Fin m) → Bool} (ok : ∀ Z, ask Z = true ↔ ZeroFeasible M K w v Z) :
    Step S w M (recover M ask) := by
  have down : ∀ A B, A ⊆ B → ZeroFeasible M K w v B → ZeroFeasible M K w v A := by
    rintro A B h ⟨y, hy, hz⟩
    exact ⟨y, hy, fun i hi => hz i (h hi)⟩
  obtain ⟨x, hx⟩ := att
  have start : ZeroFeasible M K w v ∅ := ⟨x, hx, by simp⟩
  obtain ⟨_, ⟨y, hy, hz⟩, hmax⟩ := scan_spec ok down (List.finRange m) _ start
  obtain ⟨N, hN, hd, hn, agree⟩ := face_atom exactK bound hy
  have recEq : recover M ask = N := by
    funext i
    unfold recover flipOutside
    split
    next hi => exact agree i (hz i hi)
    next hi =>
      have ne : M i ≠ N i := by
        intro he
        apply hi
        apply hmax i (by simp)
        refine ⟨ray M N, hn, ?_⟩
        intro j hj
        have eq : M j = N j := by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact he
          · exact agree j (hz j hj)
        simp [ray, (diff_zero_iff M N j).mpr eq]
      cases ha : M i <;> cases hb : N i <;> simp_all only [Bool.not_false, Bool.not_true,
        ne_eq, not_true_eq_false]
  rw [recEq]
  exact step_of_ray exactK bound hv hN hd hn

end TriangleFree
