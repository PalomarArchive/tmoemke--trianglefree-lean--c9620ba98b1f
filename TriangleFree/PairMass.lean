-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Binary

@[expose] public section

/-! Pair masses at a gate allowing all changes of even cardinality.
The construction realizes all prescribed cuts of a laminar family simultaneously.
We keep both orientations of a pair as distinct variables. Each variable contributes
its own mass just once to a cut it crosses. -/

namespace TriangleFree.PairMass
variable {ι : Type*} [DecidableEq ι]

/-- Laminarity of the cuts. The construction also treats the singleton cuts
whether or not they occur in this family. -/
def Laminar (L : Finset (Finset ι)) : Prop :=
  ∀ S ∈ L, ∀ T ∈ L, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

/-- Conditions on the prescribed cut lengths on an active set of terminals.
The inequalities hold for norms of vector sums on disjoint sets. -/
structure Lengths (A : Finset ι) (l : Finset ι → ℚ) : Prop where
  empty : l ∅ = 0
  total : l A = 0
  nonneg : ∀ S ⊆ A, 0 ≤ l S
  triangle : ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T →
    l (S ∪ T) ≤ l S + l T ∧ l S ≤ l (S ∪ T) + l T ∧ l T ≤ l (S ∪ T) + l S

/-- Two active terminals that no nonsingleton active cut separates. -/
theorem mergeable {L : Finset (Finset ι)} (hl : Laminar L)
    {A : Finset ι} (ha : 1 < A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      ∀ S ∈ L, 1 < (S ∩ A).card → (a ∈ S ↔ b ∈ S) := by
  let K := L.filter fun S => 1 < (S ∩ A).card
  by_cases hk : K.Nonempty
  · obtain ⟨T, ht, hmin⟩ := K.exists_min_image (fun S => (S ∩ A).card) hk
    obtain ⟨htL, ht'⟩ := Finset.mem_filter.mp ht
    obtain ⟨a, hat, b, hbt, hne⟩ := Finset.one_lt_card.mp ht'
    obtain ⟨haT, haA⟩ := Finset.mem_inter.mp hat
    obtain ⟨hbT, hbA⟩ := Finset.mem_inter.mp hbt
    refine ⟨a, haA, b, hbA, hne, ?_⟩
    intro S hs hs'
    rcases hl T htL S hs with h | h | h
    · exact iff_of_true (h haT) (h hbT)
    · have eq := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_inter h (Finset.Subset.refl A))
        (hmin S (Finset.mem_filter.mpr ⟨hs, hs'⟩))
      exact iff_of_true (Finset.mem_inter.mp (eq.symm ▸ hat : a ∈ S ∩ A)).1
        (Finset.mem_inter.mp (eq.symm ▸ hbt : b ∈ S ∩ A)).1
    · exact iff_of_false (Finset.disjoint_left.mp h haT) (Finset.disjoint_left.mp h hbT)
  · obtain ⟨a, haA, b, hbA, hne⟩ := Finset.one_lt_card.mp ha
    exact ⟨a, haA, b, hbA, hne, fun S hs hs' =>
      False.elim (hk ⟨S, Finset.mem_filter.mpr ⟨hs, hs'⟩⟩)⟩

/-- On the smaller ground set, the terminal a represents a and b together. -/
def expand (a b : ι) (S : Finset ι) : Finset ι := if a ∈ S then insert b S else S

theorem mem_expand {a b i : ι} {S : Finset ι} :
    i ∈ expand a b S ↔ i ∈ S ∨ (i = b ∧ a ∈ S) := by
  by_cases h : a ∈ S <;> simp [expand, h, or_comm]

theorem expand_subset {A S : Finset ι} {a b : ι} (hb : b ∈ A) (hs : S ⊆ A.erase b) :
    expand a b S ⊆ A := by
  intro i hi
  rcases mem_expand.mp hi with h | ⟨rfl, _⟩
  · exact (Finset.mem_erase.mp (hs h)).2
  · exact hb

theorem expand_union (a b : ι) (S T : Finset ι) :
    expand a b (S ∪ T) = expand a b S ∪ expand a b T := by
  ext i
  simp only [mem_expand, Finset.mem_union]
  tauto

theorem expand_disjoint {A S T : Finset ι} {a b : ι}
    (hs : S ⊆ A.erase b) (ht : T ⊆ A.erase b) (hd : Disjoint S T) :
    Disjoint (expand a b S) (expand a b T) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  rcases mem_expand.mp hi with h | ⟨e, h⟩ <;> rcases mem_expand.mp hj with k | ⟨f, k⟩
  · exact Finset.disjoint_left.mp hd h k
  · exact (Finset.mem_erase.mp (hs h)).1 f
  · exact (Finset.mem_erase.mp (ht k)).1 e
  · exact Finset.disjoint_left.mp hd h k

theorem Lengths.contract {A : Finset ι} {l : Finset ι → ℚ} (hl : Lengths A l)
    {a b : ι} (ha : a ∈ A) (hb : b ∈ A) (h : a ≠ b) :
    Lengths (A.erase b) (fun S => l (expand a b S)) where
  empty := by simp [expand, hl.empty]
  total := by simp [expand, h, ha, Finset.insert_erase hb, hl.total]
  nonneg := fun _ hs => hl.nonneg _ (expand_subset hb hs)
  triangle := by
    intro S hs T ht hd
    rw [expand_union]
    exact hl.triangle _ (expand_subset hb hs) _ (expand_subset hb ht)
      (expand_disjoint hs ht hd)

/-- Choose the mass of the new pair and the proportions of the inherited masses.
The case in which the merged length vanishes needs no division. -/
theorem proportions {x y z : ℚ} (nz : 0 ≤ z)
    (ht : z ≤ x + y ∧ x ≤ z + y ∧ y ≤ z + x) :
    ∃ h t : ℚ, 0 ≤ h ∧ 0 ≤ t ∧ t ≤ 1 ∧ h + t * z = x ∧ h + (1 - t) * z = y := by
  let h := (x + y - z) / 2
  have hh : 0 ≤ h := by unfold h; linarith
  rcases nz.eq_or_lt with hz | hz
  · refine ⟨h, 0, hh, le_rfl, zero_le_one, ?_, ?_⟩ <;> unfold h <;> linarith
  · have eq := div_mul_cancel₀ (x - h) hz.ne'
    refine ⟨h, (x - h) / z, hh, div_nonneg ?_ nz, (div_le_one₀ hz).mpr ?_, ?_, ?_⟩
    · unfold h; linarith
    · unfold h; linarith
    · linarith
    · unfold h at *; linarith


variable [Fintype ι]

/-- A nonnegative mass on ordered pairs of distinct terminals. -/
def Valid (w : ι → ι → ℚ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ (∀ i, w i i = 0)

/-- A pair changes the parity on a set exactly when it crosses its cut. -/
def crosses (S : Finset ι) (i j : ι) : ℚ := if (i ∈ S ↔ j ∈ S) then 0 else 1

def cut (w : ι → ι → ℚ) (S : Finset ι) : ℚ :=
  ∑ i, ∑ j, w i j * crosses S i j

/-- Add the new mass at (a,b) and split the previous matrix between itself
and the matrix obtained by interchanging a and b. -/
def lift (a b : ι) (h t : ℚ) (w : ι → ι → ℚ) (i j : ι) : ℚ :=
  (if i = a then (if j = b then h else 0) else 0) +
    t * w i j + (1 - t) * w (Equiv.swap a b i) (Equiv.swap a b j)

omit [Fintype ι] in
theorem Valid.lift {w : ι → ι → ℚ} (hw : Valid w) {a b : ι} (hab : a ≠ b)
    {h t : ℚ} (hh : 0 ≤ h) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Valid (lift a b h t w) := by
  constructor
  · intro i j
    refine add_nonneg (add_nonneg ?_ (mul_nonneg ht (hw.1 _ _)))
      (mul_nonneg (sub_nonneg.mpr ht') (hw.1 _ _))
    split_ifs <;> first | exact hh | exact le_rfl
  · intro i
    by_cases hi : i = a
    · subst i; simp [PairMass.lift, hw.2, hab]
    · simp [PairMass.lift, hw.2, hi]

theorem cut_permute (σ : Equiv.Perm ι) (w : ι → ι → ℚ) (S : Finset ι) :
    cut (fun i j => w (σ i) (σ j)) S = cut w (S.image σ) := by
  unfold cut
  refine Finset.sum_equiv σ (by simp) ?_
  intro i _
  refine Finset.sum_equiv σ (by simp) ?_
  intro j _
  simp [crosses, Finset.mem_image, σ.injective.eq_iff]

theorem cut_lift (a b : ι) (h t : ℚ) (w : ι → ι → ℚ) (S : Finset ι) :
    cut (lift a b h t w) S = h * crosses S a b + t * cut w S +
      (1 - t) * cut w (S.image (Equiv.swap a b)) := by
  rw [← cut_permute]
  simp only [cut, lift, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  simp [ite_mul, Finset.sum_ite_irrel]

omit [Fintype ι] in
theorem swap_same {a b : ι} {S : Finset ι} (h : a ∈ S ↔ b ∈ S) :
    S.image (Equiv.swap a b) = S := by
  ext i
  have hh : i ∈ S.image (Equiv.swap a b) ↔ Equiv.swap a b i ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
    · exact fun hi => ⟨_, hi, by simp⟩
  rw [hh]
  by_cases ha : i = a
  · subst i; simpa using h.symm
  by_cases hb : i = b
  · subst i; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem cut_lift_same {a b : ι} {S : Finset ι} (hs : a ∈ S ↔ b ∈ S)
    (h t : ℚ) (w : ι → ι → ℚ) : cut (lift a b h t w) S = cut w S := by
  rw [cut_lift, swap_same hs, crosses, ite_eq_left hs]
  ring


omit [Fintype ι] in
theorem expand_same {A S : Finset ι} {a b : ι} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (h : a ∈ S ↔ b ∈ S) :
    expand a b (S ∩ A.erase b) = S ∩ A := by
  rw [Finset.inter_erase]
  by_cases hs : a ∈ S
  · have hb' : b ∈ S ∩ A := Finset.mem_inter.mpr ⟨h.mp hs, hb⟩
    rw [expand, ite_eq_left (Finset.mem_erase.mpr ⟨hab, Finset.mem_inter.mpr ⟨hs, ha⟩⟩),
      Finset.insert_erase hb']
  · have hb' : b ∉ S ∩ A := by simp [← h, hs]
    simp [expand, Finset.erase_eq_of_notMem hb', hs]

omit [Fintype ι] in
theorem swap_inter {A : Finset ι} {a b : ι} (ha : a ∈ A) (hb : b ∈ A) (S : Finset ι) :
    S.image (Equiv.swap a b) ∩ A = (S ∩ A).image (Equiv.swap a b) := by
  rw [Finset.image_inter _ _ (Equiv.swap a b).injective, swap_same (iff_of_true ha hb)]

omit [Fintype ι] in
theorem one_inter {A S : Finset ι} {a : ι} (ha : a ∈ A) (hs : a ∈ S)
    (hc : (S ∩ A).card ≤ 1) : S ∩ A = {a} := by
  have ha' := Finset.mem_inter.mpr ⟨hs, ha⟩
  ext i
  rw [Finset.mem_singleton]
  exact ⟨fun hi => Finset.card_le_one.mp hc i hi a ha', fun e => e.symm ▸ ha'⟩

/-- All tests in the given family and all cuts seeing at most one active
terminal have prescribed length. Outside the active set the lengths vanish. -/
def Realizes (L : Finset (Finset ι)) (A : Finset ι) (l : Finset ι → ℚ)
    (w : ι → ι → ℚ) : Prop :=
  ∀ S, S ∈ L ∨ (S ∩ A).card ≤ 1 → cut w S = l (S ∩ A)

theorem Realizes.small {L : Finset (Finset ι)} {A : Finset ι} {l : Finset ι → ℚ}
    {w : ι → ι → ℚ} {a b : ι}
    (hw : Realizes L (A.erase b) (fun S => l (expand a b S)) w)
    (h : a ≠ b) (h0 : l ∅ = 0) {S : Finset ι} :
    (S ∩ A = {a} → cut w S = l {a,b}) ∧ (S ∩ A = {b} → cut w S = 0) := by
  constructor
  · intro hs
    have e : S ∩ A.erase b = {a} := by rw [Finset.inter_erase, hs]; simp [Ne.symm h]
    rw [hw S (Or.inr (by simp [e])), e]
    simp [expand, Finset.pair_comm]
  · intro hs
    have e : S ∩ A.erase b = ∅ := by rw [Finset.inter_erase, hs]; simp
    rw [hw S (Or.inr (by simp [e])), e]
    simp [expand, h0]


theorem Realizes.split {L : Finset (Finset ι)} {A : Finset ι} {l : Finset ι → ℚ}
    {w : ι → ι → ℚ} {a b : ι}
    (hw : Realizes L (A.erase b) (fun S => l (expand a b S)) w)
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (h0 : l ∅ = 0)
    (joint : ∀ S ∈ L, 1 < (S ∩ A).card → (a ∈ S ↔ b ∈ S))
    {h t : ℚ} (ex : h + t * l {a,b} = l {a}) (ey : h + (1 - t) * l {a,b} = l {b}) :
    Realizes L A l (lift a b h t w) := by
  intro S hs
  by_cases same : a ∈ S ↔ b ∈ S
  · have hs' : S ∈ L ∨ (S ∩ A.erase b).card ≤ 1 := by
      refine hs.imp_right fun hcard => ?_
      rw [Finset.inter_erase]
      exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hcard
    rw [cut_lift_same same, hw S hs']
    exact congrArg l (expand_same ha hb hne same)
  have small : (S ∩ A).card ≤ 1 :=
    hs.elim (fun hS => le_of_not_gt fun hcard => same (joint S hS hcard)) id
  rw [cut_lift, crosses, ite_eq_right same]
  by_cases sa : a ∈ S
  · have e := one_inter ha sa small
    have e' : S.image (Equiv.swap a b) ∩ A = {b} := by
      rw [swap_inter ha hb, e]; simp
    rw [(hw.small hne h0).1 e, (hw.small hne h0).2 e', e]
    simpa using ex
  · have sb : b ∈ S := by
      by_contra hb'
      exact same (iff_of_false sa hb')
    have e := one_inter hb sb small
    have e' : S.image (Equiv.swap a b) ∩ A = {a} := by
      rw [swap_inter ha hb, e]; simp
    rw [(hw.small hne h0).2 e, (hw.small hne h0).1 e', e]
    simpa using ey

omit [Fintype ι] in
theorem Lengths.split {A : Finset ι} {l : Finset ι → ℚ} (hl : Lengths A l)
    {a b : ι} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    ∃ h t : ℚ, 0 ≤ h ∧ 0 ≤ t ∧ t ≤ 1 ∧ h + t * l {a,b} = l {a} ∧
      h + (1 - t) * l {a,b} = l {b} := by
  have ha' := Finset.singleton_subset_iff.mpr ha
  have hb' := Finset.singleton_subset_iff.mpr hb
  have tri := hl.triangle _ ha' _ hb' (by simp [hne])
  apply proportions (hl.nonneg {a,b} (Finset.insert_subset_iff.mpr ⟨ha, hb'⟩))
  simpa using tri

theorem realize_active {L : Finset (Finset ι)} (hl : Laminar L)
    (A : Finset ι) (l : Finset ι → ℚ) (hc : Lengths A l) :
    ∃ w, Valid w ∧ Realizes L A l w := by
  induction A using Finset.strongInductionOn generalizing l with
  | _ A ih =>
    by_cases h : 1 < A.card
    · obtain ⟨a, ha, b, hb, hne, joint⟩ := mergeable hl h
      obtain ⟨w, hw, hr⟩ := ih _ (Finset.erase_ssubset hb) _ (hc.contract ha hb hne)
      obtain ⟨v, t, hv, ht, ht', ex, ey⟩ := hc.split ha hb hne
      exact ⟨_, hw.lift hne hv ht ht', hr.split ha hb hne hc.empty joint ex ey⟩
    · refine ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, fun _ => rfl⟩, ?_⟩
      intro S _
      by_cases hs : (S ∩ A).Nonempty
      · have e := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          ((le_of_not_gt h).trans (Finset.card_pos.mpr hs))
        simp [cut, e, hc.total]
      · simp [cut, Finset.not_nonempty_iff_eq_empty.mp hs, hc.empty]

/-- Every length function satisfying the disjoint-union inequalities and having
zero total admits nonnegative pair masses realizing any laminar family and all
singletons simultaneously. This includes the empty ground set. -/
theorem exists_pair_masses {L : Finset (Finset ι)} (hl : Laminar L)
    {l : Finset ι → ℚ} (hc : Lengths Finset.univ l) :
    ∃ w, Valid w ∧ (∀ S ∈ L, cut w S = l S) ∧ (∀ i, cut w {i} = l {i}) := by
  obtain ⟨w, hw, hr⟩ := realize_active hl _ _ hc
  refine ⟨w, hw, ?_, ?_⟩
  · intro S hs
    simpa using hr S (Or.inl hs)
  · intro i
    simpa using hr {i} (Or.inr (by simp))

end TriangleFree.PairMass
