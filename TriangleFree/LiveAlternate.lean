-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveSegment

@[expose] public section

/-!
For a center created during a phase, keep a separate maximizing
assignment that leaves all its real marks zero. Its slope after
subtracting the charges is minus the speed of this center. Comparing
with the current slope forces speed one and equality at every gate.
This avoids tracing an alternating path between the two assignments.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {d : Port n m → ℝ} {t : ℝ} {U : Assignment n m}
    {g : Finset (Port n m)} {p : Port n m}

/-- The separate collection at a center. The ordinary disagreements
are constrained separately, so any subset of the fixed targets works. -/
structure Alternate (g : Finset (Port n m)) (U : Assignment n m) : Prop where
  live : g ∈ X.L.groups
  peak : ∀ v, MaxWord (X.S v) (X.current v) (U v)
  zero : ∀ a ∈ g, U a.1 a.2 = false
  single : ∀ j ∈ X.L.groups, j ≠ g → ∃! a, a ∈ j ∧ U a.1 a.2 = true

theorem Step.alternate {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}
    (step : X.Step T Y r) : Y.Alternate T.fresh Y.A := by
  have hg : T.fresh ∈ Y.L.groups := by
    rw [step.layout]
    exact (T.mem_next step.pos).mpr (.inl rfl)
  refine ⟨hg,Y.now.peak,step.zero,?_⟩
  intro j hj ne
  have eq (a) (ha : a ∈ j) : Y.A a.1 a.2 = Y.c a := by
    by_contra b
    have e := (step.marks a ⟨j,hj,ha⟩).mp b
    exact Finset.disjoint_left.mp (Y.L.apart j hj T.fresh hg ne) ha (e.symm ▸ step.root)
  obtain ⟨a,⟨ha,on⟩,uniq⟩ := Y.now.single j hj
  exact ⟨a,⟨ha,(eq a ha).trans on⟩,fun b hb => uniq b ⟨hb.1,(eq b hb.1).symm.trans hb.2⟩⟩

theorem sum_on_groups (f : Port n m → ℝ)
    (anti : ∀ a, ¬X.L.marked a → f a + f (X.L.wire a) = 0) :
    (∑ a, f a) = ∑ j ∈ X.L.groups, ∑ a ∈ j, f a := by
  let ord (a) := if X.L.marked a then 0 else f a
  have pair (a) : ord a + ord (X.L.wire a) = 0 := by
    by_cases h : X.L.marked a
    · simp [ord,h,X.L.marked_fixed h]
    have no : ¬X.L.marked (X.L.wire a) :=
      fun ha => h ((X.L.inv a).symm.trans (X.L.marked_fixed ha) ▸ ha)
    simpa only [ord,ite_eq_right h,ite_eq_right no] using anti a h
  have cancel : ∑ a, ord a = 0 := by
    refine Finset.sum_ninvolution X.L.wire pair ?_ (fun _ => Finset.mem_univ _) X.L.inv
    intro a ne he
    have e := pair a
    rw [he] at e
    exact ne (by linarith)
  have split (a) : f a = ord a + (if X.L.marked a then f a else 0) := by
    unfold ord
    split <;> simp
  have eq : Finset.univ.filter X.L.marked = X.L.groups.biUnion id := by
    ext a
    simp [Layout.marked]
  have sep : Set.PairwiseDisjoint (↑X.L.groups) (id : Finset (Port n m) → Finset (Port n m)) :=
    fun i hi j hj => X.L.apart i hi j hj
  rw [Finset.sum_congr rfl (fun a _ => split a),Finset.sum_add_distrib,cancel,zero_add,
    ← Finset.sum_filter,eq,Finset.sum_biUnion sep]
  rfl

/-- Cancel ordinary wires. Prices need vanish only at ordinary
disagreements of the assignment in this identity. -/
theorem sum_on_marks (legal : X.L.Legal d)
    (fixed : ∀ a : Port n m, U a.1 a.2 ≠ U (X.L.wire a).1 (X.L.wire a).2 → d a = 0) :
    (∑ v, pay (fun i => d (v,i)) (U v)) =
      ∑ j ∈ X.L.groups, ∑ a ∈ j, d a * asScalar (U a.1 a.2) := by
  let f (a : Port n m) := d a * asScalar (U a.1 a.2)
  change (∑ v, ∑ i, f (v,i)) = _
  rw [← Fintype.sum_prod_type (f := f)]
  refine X.sum_on_groups f ?_
  intro a h
  by_cases e : U a.1 a.2 = U (X.L.wire a).1 (X.L.wire a).2
  · simp [f,(X.L.legal_iff.mp legal).2 a h,e]
  simp [f,(X.L.legal_iff.mp legal).2 a h,fixed a e]

namespace Alternate
variable {X} (alt : X.Alternate g U)
include alt

theorem slope (legal : X.L.Legal d)
    (fixed : ∀ a : Port n m, U a.1 a.2 ≠ U (X.L.wire a).1 (X.L.wire a).2 → d a = 0)
    (hp : p ∈ g) :
    (∑ v, pay (fun i => d (v,i)) (U v)) -
      (∑ j ∈ X.L.groups, ∑ a ∈ j, d a * asScalar (X.c a)) = -d p := by
  have single (j) (hj : j ∈ X.L.groups) (b : Port n m → Bool)
      (hs : ∃! a, a ∈ j ∧ b a = true) (a) (ha : a ∈ j) :
      ∑ q ∈ j, d q * asScalar (b q) = d a := by
    obtain ⟨r,⟨hr,on⟩,uniq⟩ := hs
    rw [Finset.sum_eq_single_of_mem r hr]
    · simp [asScalar,on,(X.L.legal_iff.mp legal).1 j hj r hr a ha]
    intro q hq ne
    have off : b q ≠ true := fun h => ne (uniq q ⟨hq,h⟩)
    simp [asScalar,off]
  rw [X.sum_on_marks legal fixed,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem g alt.live]
  · rw [single g alt.live X.c (X.now.single g alt.live) p hp,
      Finset.sum_eq_zero (fun q hq => by simp [asScalar,alt.zero q hq]),zero_sub]
  intro j hj ne
  obtain ⟨a,ha⟩ := X.L.present j hj
  exact sub_eq_zero.mpr ((single j hj (fun q => U q.1 q.2) (alt.single j hj ne) a ha).trans
    (single j hj X.c (X.now.single j hj) a ha).symm)

theorem speed (dir : X.Direction d)
    (fixed : ∀ a : Port n m, U a.1 a.2 ≠ U (X.L.wire a).1 (X.L.wire a).2 → d a = 0)
    (hp : p ∈ g) : 1 ≤ d p := by
  have le : (∑ v, pay (fun i => d (v,i)) (U v)) ≤ ∑ v, pay (fun i => d (v,i)) (X.A v) :=
    Finset.sum_le_sum fun v _ =>
      (turn_rates (X.exchange v) (X.now.peak v) _).mp (dir.safe v) _ (alt.peak v)
  linarith [dir.slope,alt.slope dir.legal fixed hp]

theorem equal_rates (dir : X.Direction d)
    (fixed : ∀ a : Port n m, U a.1 a.2 ≠ U (X.L.wire a).1 (X.L.wire a).2 → d a = 0)
    (cap : ∀ a ∈ g, d a ≤ 1) (v) :
    pay (fun i => d (v,i)) (U v) = pay (fun i => d (v,i)) (X.A v) := by
  have le (w) : pay (fun i => d (w,i)) (U w) ≤ pay (fun i => d (w,i)) (X.A w) :=
    (turn_rates (X.exchange w) (X.now.peak w) _).mp (dir.safe w) _ (alt.peak w)
  by_contra ne
  have strict := Finset.sum_lt_sum (fun w _ => le w)
    ⟨v,Finset.mem_univ v,lt_of_le_of_ne (le v) ne⟩
  obtain ⟨a,ha⟩ := X.L.present g alt.live
  linarith [cap a ha,dir.slope,alt.slope dir.legal fixed ha]

theorem persists (seg : X.LiveSegment d t)
    (fixed : ∀ a : Port n m, U a.1 a.2 ≠ U (X.L.wire a).1 (X.L.wire a).2 → d a = 0)
    (cap : ∀ a ∈ g, d a ≤ 1) (s) (hs : 0 ≤ s) (hst : s ≤ t) :
    (X.refresh (seg.keep s hs hst)).Alternate g U := by
  refine ⟨alt.live,?_,alt.zero,alt.single⟩
  intro v
  have h := (seg.keep s hs hst).peak v
  change MaxWord (X.S v) (shift X.G (X.along d s) v) (U v)
  rw [X.along_current] at h ⊢
  exact neutral_tight (X.now.peak v) (alt.peak v) (alt.equal_rates seg.direction fixed cap v) h

theorem protected_fee (dir : X.Direction d)
    (fixed : ∀ a : Port n m, U a.1 a.2 ≠ U (X.L.wire a).1 (X.L.wire a).2 → d a = 0)
    (hp : p ∈ g) {s : ℝ} (hs : 0 < s) : 0 < X.along d s p := by
  exact add_pos_of_nonneg_of_pos (X.now.funds.nonneg p ⟨g,alt.live,hp⟩)
    (mul_pos hs (zero_lt_one.trans_le (alt.speed dir fixed hp)))

end Alternate
end TriangleFree.Search.Position
