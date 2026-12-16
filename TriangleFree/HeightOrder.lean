-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Permutation

@[expose] public section

/-!
Sorting a finite list along a continuous path of heights. At each time
before the endpoint we may permute a whole level of equal height. This
suffices even at simultaneous crossings or on intervals of persistent ties.
-/
namespace TriangleFree.Search.HeightOrder

variable {α : Type*} {h : α → ℝ} {ok : List α → Prop} {L R : List α}

def Desc (h : α → ℝ) (L : List α) : Prop :=
  L.Pairwise (fun a b => h b ≤ h a)

/-- Closure under reordering a nonempty maximal block of equal height. -/
def Blocks (h : α → ℝ) (ok : List α → Prop) (L : List α) : Prop :=
  ∀ U B C V : List α, ∀ r : ℝ, (U ++ B ++ V).Perm L →
    Desc h (U ++ B ++ V) → ok (U ++ B ++ V) → B ≠ [] →
    (∀ x ∈ U, r < h x) → (∀ x ∈ B, h x = r) → (∀ x ∈ V, h x < r) →
    B.Perm C → ok (U ++ C ++ V)

/-- The analogous operation on a sublist of a level. -/
def Ties (h : α → ℝ) (ok : List α → Prop) (L : List α) : Prop :=
  ∀ U B C V : List α, ∀ r : ℝ, (U ++ B ++ V).Perm L →
    Desc h (U ++ B ++ V) → ok (U ++ B ++ V) → B ≠ [] →
    (∀ x ∈ B, h x = r) → B.Perm C → ok (U ++ C ++ V)

theorem Desc.split (s : Desc h L) (P : α → Prop)
    (mono : ∀ a b, h b ≤ h a → P b → P a) :
    ∃ U V : List α, L = U ++ V ∧ (∀ x ∈ U, P x) ∧ (∀ x ∈ V, ¬ P x) := by
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨top, tail⟩ := List.pairwise_cons.mp s
    by_cases ha : P a
    · obtain ⟨U, V, eq, up, low⟩ := ih tail
      exact ⟨a :: U, V, by rw [eq, List.cons_append], List.forall_mem_cons.mpr ⟨ha, up⟩, low⟩
    exact ⟨[], a :: L, rfl, by simp, List.forall_mem_cons.mpr
      ⟨ha, fun b hb => mt (mono a b (top b hb)) ha⟩⟩

theorem Blocks.ties (blocks : Blocks h ok L) : Ties h ok L := by
  intro U B C V r p sorted good ne flat perm
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil B ne
  obtain ⟨ub, sv, right⟩ := List.pairwise_append.mp sorted
  obtain ⟨su, _, left⟩ := List.pairwise_append.mp ub
  obtain ⟨P, X, rfl, high, hx⟩ := Desc.split su (fun x => r < h x)
    (fun _ _ hab hb => lt_of_lt_of_le hb hab)
  obtain ⟨Y, Q, rfl, hy, low⟩ := Desc.split sv (fun x => r ≤ h x)
    (fun _ _ hab hb => le_trans hb hab)
  have ex (x) (m : x ∈ X) : h x = r :=
    le_antisymm (le_of_not_gt (hx x m)) ((flat a ha) ▸
      left x (List.mem_append_right _ m) a ha)
  have ey (y) (m : y ∈ Y) : h y = r :=
    le_antisymm (by
      rw [← flat a ha]
      exact right a (List.mem_append_right _ ha) y (List.mem_append_left _ m)) (hy y m)
  have result := blocks P (X ++ B ++ Y) (X ++ C ++ Y) Q r
    (by simpa only [List.append_assoc] using p)
    (by simpa only [List.append_assoc] using sorted)
    (by simpa only [List.append_assoc] using good)
    (by simp [ne]) high
    (List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨ex, flat⟩, ey⟩)
    (fun x m => lt_of_not_ge (low x m)) ((perm.append_left X).append_right Y)
  simpa only [List.append_assoc] using result

/-- Two decreasing orders of the same entries differ only by tie moves. -/
theorem Ties.all (ties : Ties h ok L) (source : Desc h L) (good : ok L)
    (p : R.Perm L) (target : Desc h R) : ok R := by
  induction R generalizing L ok with
  | nil => exact p.nil_eq.symm ▸ good
  | cons a R ih =>
    obtain ⟨U, V, rfl⟩ := List.append_of_mem (p.mem_iff.mp List.mem_cons_self)
    have rest : R.Perm (U ++ V) := (p.trans List.perm_middle).cons_inv
    obtain ⟨top, tr⟩ := List.pairwise_cons.mp target
    have ub (b) (hb : b ∈ U ++ V) := top b (rest.mem_iff.mpr hb)
    have eq (b) (hb : b ∈ U) : h b = h a :=
      le_antisymm (ub b (List.mem_append_left _ hb))
        ((List.pairwise_append.mp source).2.2 b hb a List.mem_cons_self)
    have first : ok (a :: (U ++ V)) := by
      have move : (U ++ [a]).Perm (a :: U) := by
        simp
      have result := ties [] (U ++ [a]) (a :: U) V (h a)
        (by simp) (by simpa using source) (by simpa using good) (by simp)
        (List.forall_mem_append.mpr ⟨eq, by simp⟩) move
      simpa using result
    apply ih (ok := fun T => ok (a :: T)) (L := U ++ V) ?_
      (List.Pairwise.sublist ((List.sublist_cons_self a V).append_left U) source)
      first rest tr
    intro P B C Q r q sorted g ne e bc
    exact ties (a :: P) B C Q r ((q.cons a).trans List.perm_middle.symm)
      (List.pairwise_cons.mpr ⟨fun b hb => ub b (q.mem_iff.mp hb), sorted⟩) g ne e bc

theorem Blocks.all (blocks : Blocks h ok L) (source : Desc h L) (good : ok L)
    (p : R.Perm L) (target : Desc h R) : ok R :=
  blocks.ties.all source good p target

theorem Blocks.perm (blocks : Blocks h ok L) (p : R.Perm L) : Blocks h ok R :=
  fun U B C V r q => blocks U B C V r (q.trans p)

theorem exists_order (h : α → ℝ) (L : List α) : ∃ R, List.Perm R L ∧ Desc h R := by
  let rel := fun a b => decide (h b ≤ h a)
  refine ⟨_, L.mergeSort_perm rel, ?_⟩
  have tr : ∀ a b c, rel a b = true → rel b c = true → rel a c = true := by
    simp only [rel, decide_eq_true_eq]
    exact fun _ _ _ ab bc => bc.trans ab
  have tot : ∀ a b, (rel a b || rel b a) = true := by
    simp only [rel, Bool.or_eq_true, decide_eq_true_eq]
    exact fun a b => le_total (h b) (h a)
  simpa only [Desc, rel, decide_eq_true_eq] using List.pairwise_mergeSort tr tot L

variable {w : α → ℝ → ℝ} {l : ℝ}

theorem isClosed_desc (cont : ∀ a, Continuous (w a)) (L : List α) :
    IsClosed {t | Desc (fun a => w a t) L} := by
  induction L with
  | nil => simp [Desc]
  | cons a L ih =>
    have top : IsClosed {t | ∀ b ∈ L, w b t ≤ w a t} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_le (cont b) (cont a)
    simpa only [Desc, List.pairwise_cons, Set.ofPred_and] using top.inter ih

/-- All times at which there is a sorted permutation satisfying a fixed predicate. -/
def Times (w : α → ℝ → ℝ) (ok : List α → Prop) (L : List α) : Set ℝ :=
  {t | ∃ R, List.Perm R L ∧ Desc (fun a => w a t) R ∧ ok R}

theorem isClosed_times (cont : ∀ a, Continuous (w a)) (ok : List α → Prop) (L : List α) :
    IsClosed (Times w ok L) := by
  have fin : {R | List.Perm R L ∧ ok R}.Finite :=
    L.permutations.finite_toSet.subset fun _ hr => List.mem_permutations.mpr hr.1
  have eq : Times w ok L =
      ⋃ R ∈ {R | List.Perm R L ∧ ok R}, {t | Desc (fun a => w a t) R} := by
    ext t
    simp only [Times, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨R, p, s, g⟩ => ⟨R, ⟨p, g⟩, s⟩, fun ⟨R, ⟨p, g⟩, s⟩ => ⟨R, p, s, g⟩⟩
  rw [eq]
  exact fin.isClosed_biUnion fun R _ => isClosed_desc cont R

/-- A failed endpoint would separate a real interval into good and bad orders.
Both sets of times are closed, so some earlier time would have both kinds. -/
theorem endpoint_of_all (cont : ∀ a, Continuous (w a)) (hl : 0 ≤ l)
    (start : Desc (fun a => w a 0) L) (init : ok L)
    (step : ∀ t, 0 ≤ t → t < l → ∀ U V : List α, U.Perm L → V.Perm L →
      Desc (fun a => w a t) U → Desc (fun a => w a t) V → ok U → ok V) :
    ∃ R, List.Perm R L ∧ Desc (fun a => w a l) R ∧ ok R := by
  by_contra fail
  let bad := fun R => ¬ ok R
  have cover : Set.Icc 0 l ⊆ Times w ok L ∪ Times w bad L := by
    intro t _
    obtain ⟨R, p, s⟩ := exists_order (fun a => w a t) L
    by_cases g : ok R
    · exact .inl ⟨R, p, s, g⟩
    exact .inr ⟨R, p, s, g⟩
  have fin : l ∈ Times w bad L := by
    obtain ⟨R, p, s⟩ := exists_order (fun a => w a l) L
    exact ⟨R, p, s, fun g => fail ⟨R, p, s, g⟩⟩
  obtain ⟨t, ⟨ht, bound⟩, good, V, q, sv, ng⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _
      (isClosed_times cont ok L) (isClosed_times cont bad L) cover
      ⟨0, ⟨le_rfl, hl⟩, L, List.Perm.refl _, start, init⟩ ⟨l, ⟨hl, le_rfl⟩, fin⟩
  have lt : t < l := lt_of_le_of_ne bound fun eq => fail (eq ▸ good)
  obtain ⟨U, p, su, g⟩ := good
  exact ng (step t ht lt U V p q su sv g)

/-- Only maximal tie blocks strictly before the endpoint need to be movable. -/
theorem endpoint (cont : ∀ a, Continuous (w a)) (hl : 0 ≤ l)
    (start : Desc (fun a => w a 0) L) (init : ok L)
    (step : ∀ t, 0 ≤ t → t < l → Blocks (fun a => w a t) ok L) :
    ∃ R, List.Perm R L ∧ Desc (fun a => w a l) R ∧ ok R := by
  apply endpoint_of_all cont hl start init
  intro t ht lt U V p q su sv g
  exact ((step t ht lt).perm p).all su g (q.trans p.symm) sv

theorem interior (cont : ∀ a, Continuous (w a))
    (start : Desc (fun a => w a 0) L) (init : ok L)
    (step : ∀ t, 0 ≤ t → t < l → Blocks (fun a => w a t) ok L)
    {t : ℝ} (ht : 0 ≤ t) (lt : t < l) (p : R.Perm L)
    (s : Desc (fun a => w a t) R) : ok R := by
  obtain ⟨U, q, su, g⟩ := endpoint cont ht start init fun u hu le => step u hu (le.trans lt)
  exact ((step t ht lt).perm q).all su g (p.trans q.symm) s

/-- For a new row at time zero its price can still be zero. No movement
at nonpositive heights is necessary if there is at most one such row. -/
def PositiveBlocks (h : α → ℝ) (ok : List α → Prop) (L : List α) : Prop :=
  ∀ U B C V : List α, ∀ r : ℝ, (U ++ B ++ V).Perm L →
    Desc h (U ++ B ++ V) → ok (U ++ B ++ V) → B ≠ [] → 0 < r →
    (∀ x ∈ U, r < h x) → (∀ x ∈ B, h x = r) → (∀ x ∈ V, h x < r) →
    B.Perm C → ok (U ++ C ++ V)

theorem PositiveBlocks.blocks (step : PositiveBlocks h ok L)
    (unique : ∀ a ∈ L, ∀ b ∈ L, h a ≤ 0 → h b ≤ 0 → a = b) : Blocks h ok L := by
  intro U B C V r p sorted good ne high flat low perm
  rcases lt_or_ge 0 r with pos | nonpos
  · exact step U B C V r p sorted good ne pos high flat low perm
  have mem (a) (ha : a ∈ B) : a ∈ L :=
    p.mem_iff.mp (List.mem_append_left _ (List.mem_append_right _ ha))
  have trivialOrder (A : List α) : A.Pairwise (fun _ _ => True) := by
    induction A with
    | nil => exact .nil
    | cons _ _ ih => exact List.pairwise_cons.mpr ⟨fun _ _ => trivial, ih⟩
  have eq : B = C := perm.eq_of_pairwise (fun a b ha hb _ _ =>
    unique a (mem a ha) b (mem b (perm.mem_iff.mpr hb))
      ((flat _ ha).trans_le nonpos) ((flat _ (perm.mem_iff.mpr hb)).trans_le nonpos))
    (trivialOrder B) (trivialOrder C)
  rwa [← eq]

theorem positive_endpoint (cont : ∀ a, Continuous (w a)) (hl : 0 ≤ l)
    (start : Desc (fun a => w a 0) L) (init : ok L)
    (unique : ∀ a ∈ L, ∀ b ∈ L, w a 0 ≤ 0 → w b 0 ≤ 0 → a = b)
    (positive : ∀ t, 0 < t → t < l → ∀ a ∈ L, 0 < w a t)
    (step : ∀ t, 0 ≤ t → t < l → PositiveBlocks (fun a => w a t) ok L) :
    ∃ R, List.Perm R L ∧ Desc (fun a => w a l) R ∧ ok R := by
  apply endpoint cont hl start init
  intro t ht lt
  apply (step t ht lt).blocks
  rcases ht.eq_or_lt with rfl | pos
  · exact unique
  exact fun a ha _ _ neg _ => False.elim ((positive t pos lt a ha).not_ge neg)

/-- Split a sorted nonnegative list immediately before the zero rows. -/
theorem Desc.zero_cut (sorted : Desc h L) (nn : ∀ a ∈ L, 0 ≤ h a) :
    ∃ U V : List α, L = U ++ V ∧ (∀ a ∈ U, 0 < h a) ∧ (∀ a ∈ V, h a = 0) := by
  obtain ⟨U, V, rfl, up, low⟩ := sorted.split (fun a => 0 < h a)
    (fun _ _ ab hb => lt_of_lt_of_le hb ab)
  exact ⟨U, V, rfl, up, fun a ha =>
    le_antisymm (le_of_not_gt (low a ha)) (nn a (List.mem_append_right _ ha))⟩

/-- An affine motion with positive interior and a possible newly inserted
row at price zero ends in a permissible positive prefix and a zero suffix. -/
theorem affine_cut (p d : α → ℝ) (hl : 0 ≤ l)
    (start : Desc p L) (init : ok L)
    (unique : ∀ a ∈ L, ∀ b ∈ L, p a ≤ 0 → p b ≤ 0 → a = b)
    (positive : ∀ t, 0 < t → t < l → ∀ a ∈ L, 0 < p a + t * d a)
    (nn : ∀ a ∈ L, 0 ≤ p a + l * d a)
    (step : ∀ t, 0 ≤ t → t < l → PositiveBlocks (fun a => p a + t * d a) ok L) :
    ∃ U V : List α, (U ++ V).Perm L ∧ Desc (fun a => p a + l * d a) (U ++ V) ∧
      ok (U ++ V) ∧ (∀ a ∈ U, 0 < p a + l * d a) ∧ (∀ a ∈ V, p a + l * d a = 0) := by
  obtain ⟨R, q, sorted, good⟩ := positive_endpoint (w := fun a t => p a + t * d a)
    (fun _ => continuous_const.add (continuous_id'.mul continuous_const)) hl
    (by simpa using start) init (by simpa using unique) positive step
  obtain ⟨U, V, rfl, up, low⟩ := sorted.zero_cut fun a ha => nn a (q.mem_iff.mp ha)
  exact ⟨U, V, q, sorted, good, up, low⟩

end TriangleFree.Search.HeightOrder
