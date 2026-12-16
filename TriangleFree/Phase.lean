-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnsShrink

@[expose] public section

/-!
Length of a search phase. The input is any prefix of nonaugmenting
events. We require persistence of new centers and the two incidence
bounds at each snapshot. Between structural changes the reached set
grows or a simultaneous price step ends with unchanged search data.
In the latter case strict decrease is proved from the gate tables.
-/

namespace TriangleFree.Search.Phase
open Dual

/-- The accounting identity counts all live centers, including absorbed
centers. Old and fresh refer to the beginning of the current phase. -/
structure Snapshot (m : ℕ) where
  wires : ℕ
  active : ℕ
  old : ℕ
  fresh : ℕ
  reached : ℕ
  decreasing : ℕ
  balance : old + fresh + wires = m + active
  incident : active ≤ wires
  live : active ≤ old + fresh
  ports : reached ≤ 2 * wires
  dormant : decreasing ≤ active

variable {m : ℕ} {x y : Snapshot m}
  {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]

theorem live_le (x : Snapshot m) : x.old + x.fresh ≤ m := by
  have := x.balance
  have := x.incident
  omega

theorem reached_le (x : Snapshot m) : x.reached ≤ 2 * m := by
  have := x.balance
  have := x.live
  have := x.ports
  omega

theorem decreasing_le (x : Snapshot m) : x.decreasing ≤ m :=
  x.dormant.trans (x.live.trans (live_le x))

/-- The number of old centers cannot increase, and no new center may
disappear before augmentation. Multiple removals may form one event. -/
def Structural (x y : Snapshot m) : Prop :=
  y.old ≤ x.old ∧ x.fresh ≤ y.fresh ∧ (y.old < x.old ∨ x.fresh < y.fresh)

/-- Data at two successive price steps with unchanged reachability.
The numbers of decreasing centers are the actual sizes before and
after recomputing the rule. -/
def Stagnant (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    (a b : ℕ) : Prop :=
  ∃ (n r k c : ℕ) (B : Sweep 𝕂 n r k) (S : Domain n r) (F : Table n r 𝕂)
    (X : Assignment n r) (t : 𝕂) (M N : Dormant 𝕂 (Port n r) (Fin c))
    (D E : Finset (Fin c)),
    D.card = a ∧ E.card = b ∧ B.Segment S F X t ∧ ¬ B.Vanishes t ∧
    M.SameInputs N ∧ M.Finished D ∧ N.Finished E ∧
    (∀ v, M.AtGate (fun i => (v,i)) (S v) (F v) (X v)) ∧
    (∀ v, N.AtGate (fun i => (v,i)) (S v) (motion (F v) (B.prices v) t) (X v)) ∧
    ∀ v i, rate (B.prices v) (X v) i = M.rates D (v,i)

theorem Stagnant.shrink {a b : ℕ} (h : Stagnant 𝕂 a b) : b < a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,seg,noFee,same,old,new,start,last,rates⟩ := h
  exact Finset.card_lt_card (seg.shrink noFee same old new start last rates)

/-- One transition before the final augmentation. A price step ending
in a structural change is counted with that change. -/
def Event (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    (x y : Snapshot m) : Prop :=
  Structural x y ∨
    (x.old = y.old ∧ x.fresh = y.fresh ∧
      (x.reached < y.reached ∨
        (x.reached = y.reached ∧ Stagnant 𝕂 x.decreasing y.decreasing)))

def epoch (x : Snapshot m) := (m - x.old) + x.fresh
def offset (x : Snapshot m) := x.reached * (m + 1) + (m - x.decreasing)
def width (m : ℕ) := (2 * m + 1) * (m + 1)
def rank (x : Snapshot m) := epoch x * width m + offset x
def budget (m : ℕ) := (2 * m + 1) * width m

theorem epoch_le (x : Snapshot m) : epoch x ≤ 2 * m := by
  have := live_le x
  unfold epoch
  omega

theorem Structural.progress (h : Structural x y) : epoch x < epoch y := by
  have := live_le x
  unfold Structural at h
  unfold epoch
  omega

private theorem next_block {i j b u v : ℕ} (h : i < j) (hu : u < b) :
    i * b + u < j * b + v := by
  have e := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at e
  omega

theorem offset_lt (x : Snapshot m) : offset x < width m := by
  have h := Nat.mul_le_mul_right (m + 1) (reached_le x)
  unfold offset width
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem rank_lt (x : Snapshot m) : rank x < budget m := by
  simpa only [rank,budget,Nat.add_zero,Nat.succ_eq_add_one] using
    next_block (v := 0) (Nat.lt_succ_of_le (epoch_le x)) (offset_lt x)

theorem Event.progress (h : Event 𝕂 x y) : rank x < rank y := by
  rcases h with change | ⟨old,fresh,step⟩
  · exact next_block change.progress (offset_lt x)
  have he : epoch x = epoch y := by simp [epoch,old,fresh]
  unfold rank
  rw [he]
  apply Nat.add_lt_add_left
  rcases step with grow | ⟨eq,same⟩
  · exact next_block grow (Nat.lt_succ_of_le (Nat.sub_le m x.decreasing))
  have := same.shrink
  have := decreasing_le x
  unfold offset
  rw [eq]
  omega

/-- A prefix, indexed by the number of completed events. Values beyond
the last index are unrestricted. -/
def Prefix (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
    (x : ℕ → Snapshot m) (t : ℕ) : Prop :=
  ∀ i, i < t → Event 𝕂 (x i) (x (i+1))

variable {seq : ℕ → Snapshot m} {t : ℕ}

theorem Prefix.earlier (h : Prefix 𝕂 seq (t+1)) : Prefix 𝕂 seq t :=
  fun i hi => h i (Nat.lt_succ_of_lt hi)

theorem Prefix.progress (h : Prefix 𝕂 seq t) :
    rank (seq 0) + t ≤ rank (seq t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have inc := (h t (Nat.lt_succ_self t)).progress
    exact Nat.succ_le_of_lt ((ih h.earlier).trans_lt inc)

/-- Before the next structural change there are fewer than
(2m+1)(m+1) events. -/
theorem Prefix.epoch_bound (h : Prefix 𝕂 seq t)
    (same : epoch (seq 0) = epoch (seq t)) : t < width m := by
  have prog := h.progress
  unfold rank at prog
  rw [same] at prog
  have := offset_lt (seq t)
  omega

/-- Count a simultaneous removal once, even if several old centers disappear. -/
def changes (seq : ℕ → Snapshot m) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, if epoch (seq i) < epoch (seq (i+1)) then 1 else 0

theorem Prefix.changes_le (h : Prefix 𝕂 seq t) :
    epoch (seq 0) + changes seq t ≤ epoch (seq t) := by
  induction t with
  | zero => simp [changes]
  | succ t ih =>
    have prev := ih h.earlier
    have he : epoch (seq t) ≤ epoch (seq (t+1)) := by
      rcases h t (Nat.lt_succ_self t) with change | ⟨old,fresh,_⟩
      · exact change.progress.le
      simp [epoch,old,fresh]
    unfold changes at prev ⊢
    rw [Finset.sum_range_succ]
    split <;> omega

theorem Prefix.structural_bound (h : Prefix 𝕂 seq t) : changes seq t ≤ 2*m := by
  have := h.changes_le
  have := epoch_le (seq t)
  omega

/-- The extra unit allows the final augmentation. No termination
assumption is needed to bound an arbitrary finite prefix. -/
theorem Prefix.bound (h : Prefix 𝕂 seq t) : t + 1 ≤ (2*m+1)^2 * (m+1) := by
  have he : budget m = (2*m+1)^2 * (m+1) := by
    unfold budget width
    ring
  have lt := rank_lt (seq t)
  rw [he] at lt
  have := h.progress
  omega

theorem no_infinite (seq : ℕ → Snapshot m) :
    ¬ (∀ i, Event 𝕂 (seq i) (seq (i+1))) := by
  intro all
  have h : Prefix 𝕂 seq ((2*m+1)^2 * (m+1)) := fun i _ => all i
  exact Nat.not_succ_le_self _ h.bound

end TriangleFree.Search.Phase
