-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FacePlan
public import StrongFace.FaceScan
public import StrongFace.FaceBounds
public import StrongFace.FaceFast

/-!
# Discovering directions of small objective loss

A failed test replaces a unit row by a difference of feasible words.
The new row has small loss and a nonzero product with the corresponding
cofactor column. Each replacement adds a pivot and preserves nonsingularity.
-/
@[expose] public section
namespace StrongFace
variable {m : ℕ} {S : Set (Z m)} {O : Z m → Z m}
  {b p x : Z m} {J I : Finset (Fin m)} {M : Mat m} {i : ℕ}

structure Frame (J : Finset (Fin m)) (p : Z m) (I : Finset (Fin m))
    (M : Mat m) : Prop where
  sub : I ⊆ J
  small : ∀ i j, |M i j| ≤ 1
  nonsing : M.det ≠ 0
  unit : ∀ i, i ∉ I → ∀ j, M i j = if j = i then 1 else 0
  near : ∀ i ∈ I, |M i ⬝ᵥ p| ≤ tol m I.card

theorem Frame.start (J : Finset (Fin m)) (p : Z m) : Frame J p ∅ 1 := by
  refine ⟨Finset.empty_subset _, ?_, by simp, ?_, by simp⟩
  · intro j k
    rw [Matrix.one_apply]
    split <;> simp
  · intro j _ k
    by_cases hj : j = k
    · subst k; simp
    · simp [hj, Ne.symm hj]

theorem Frame.count (h : Frame J p I M) : I.card ≤ m := by
  have hj : J.card ≤ m := by simpa using Finset.card_le_univ J
  exact (Finset.card_le_card h.sub).trans hj

theorem Frame.extend (h : Frame J p I M) {j : Fin m} {d : Z m}
    (hj : j ∈ J) (hi : j ∉ I) (hn : d ⬝ᵥ normal M j ≠ 0)
    (hd : ∀ k, |d k| ≤ 1)
    (hl : |d ⬝ᵥ p| ≤ probe m I.card * ((m:ℤ)*m.factorial)) :
    Frame J p (insert j I) (M.updateRow j d) := by
  refine ⟨Finset.insert_subset hj h.sub, ?_, by rw [update_det]; exact hn, ?_, ?_⟩
  · intro a k
    by_cases ha : a = j
    · subst a
      simpa using hd k
    · simpa [Matrix.updateRow_ne ha] using h.small a k
  · intro a ha k
    simp only [Finset.mem_insert, not_or] at ha
    rw [Matrix.updateRow_ne ha.1, h.unit a ha.2]
  · intro a ha
    rw [Finset.card_insert_of_notMem hi]
    rcases Finset.mem_insert.mp ha with he | he
    · subst a
      rw [Matrix.updateRow_self]
      exact hl.trans (probe_next _ _)
    · have hne : a ≠ j := by rintro rfl; contradiction
      rw [Matrix.updateRow_ne hne]
      exact (h.near a he).trans (tol_grow _ _)

theorem Frame.shrink (h : Frame J p I M)
    (hp : supp J p) (hmax : ∃ k, |p k| = scale m) : I.card < J.card := by
  obtain ⟨k,hk⟩ := hmax
  have hn := incomplete h.small h.nonsing (tol_pos _ _).le h.near h.unit hp
    ⟨k,by rw [hk]; exact scale_large h.count⟩
  exact Finset.card_lt_card ⟨h.sub,hn⟩

theorem packed_cost {r : Z m} (hb : Bdd b (reserve m i))
    (hr : Bdd r (budget m)) : Bdd (pack (budget m) b r) (reserve m (i+1)) :=
  fun k => (pack_bound (budget_pos _).le hb hr k).trans (reserve_next _ _)

theorem packed_best {r : Z m} (hs : Binary S) (ho : Correct S O)
    (b : Z m) (hr : Bdd r (budget m)) :
    O (pack (budget m) b r) ∈ face (face S b) r := by
  rw [← pack_face hs ⟨_,ho b⟩ (budget_pos _).le hr]
  exact ho _

theorem Binary.face (hs : Binary S) (b : Z m) : Binary (StrongFace.face S b) :=
  fun x hx y hy => hs x hx.1 y hy.1

/-- Cache the 2m answers before selecting a pivot. -/
def cache (ans : Fin m → Bool → Z m) : Fin m → Bool → Z m :=
  let a := freezeMat (Matrix.of fun j => ans j false)
  let b := freezeMat (Matrix.of fun j => ans j true)
  fun j s => if s then b j else a j

theorem cache_eq (ans : Fin m → Bool → Z m) : cache ans = ans := by
  funext j s i
  cases s <;> simp [cache,freezeMat_eq]

def grow (J : Finset (Fin m)) (b p x : Z m)
    (nextPass : Finset (Fin m) → Mat m → Cofactors m → Plan m) :
    ℕ → Finset (Fin m) → Mat m → Cofactors m → Plan m
  | 0, I, M, c => nextPass I M c
  | k+1, I, M, c =>
    let B := probe m I.card
    .batch (fun j s => pack (budget m) b (test p (c.v j) B s)) fun ans =>
      match fastScan J I c p x B (cache ans) with
      | none => nextPass I M c
      | some (j,y) =>
        let d := freeze (y-x)
        grow J b p x nextPass k (insert j I) (freezeMat (M.updateRow j d)) (advance c j d)

theorem grow_spec {k q t : ℕ} {w : R m} {P : Z m → Prop}
    {nextPass : Finset (Fin m) → Mat m → Cofactors m → Plan m}
    (hs : Binary S) (ho : Correct S O) (hb : Bdd b (reserve m i)) (hi : i+1 ≤ m)
    (hp : Bdd p (scale m)) (hx : x ∈ face (face S b) p)
    (finish : ∀ I M, Frame J p I M →
      Clean (face S b) J I M p x (probe m I.card) →
        ∀ r, q ≤ r → Valid O w P (nextPass I M (Cofactors.ofMatrix M)) r t)
    (fr : Frame J p I M) (fuel : m < I.card + k) :
    Valid O w P (grow J b p x nextPass k I M (Cofactors.ofMatrix M)) (q + 2*m*k) t := by
  induction k generalizing I M with
  | zero => have := fr.count; omega
  | succ k ih =>
    let B := probe m I.card
    have hB : 0 ≤ B := le_trans (by positivity) (probe_large m I.card).le
    have bounds (j : Fin m) (s : Bool) :
        Bdd (test p (normal M j) B s) (budget m) :=
      fun l => (test_bound s hp (normal_bound fr.small j) hB l).trans (probe_budget fr.count)
    let ans := fun j s => O (pack (budget m) b (test p (normal M j) B s))
    have ha (j : Fin m) (s : Bool) : ans j s ∈ face (face S b) (test p (normal M j) B s) :=
      packed_best hs ho b (bounds j s)
    rw [grow]
    refine Valid.batch (fun j s l => (packed_cost hb (bounds j s) l).trans
      (reserve_mono hi)) (by rw [Nat.mul_succ]; omega) ?_
    rw [show q + 2*m*(k+1) - 2*m = q + 2*m*k by rw [Nat.mul_succ]; omega]
    rw [cache_eq,fastScan_spec,show (Cofactors.ofMatrix M).v = normal M from rfl]
    cases he : scan J I M p x (probe m I.card) ans with
    | none => exact finish I M fr (scan_none ha hB he) _ (Nat.le_add_right _ _)
    | some z =>
      obtain ⟨j,y⟩ := z
      obtain ⟨hj,hi',hn,hd,hl⟩ := scan_some (hs.face b) fr.small hx ha hB he
      simp only [freeze_eq, freezeMat_eq, advance_spec fr.nonsing]
      exact ih (fr.extend hj hi' hn hd hl) (by rw [Finset.card_insert_of_notMem hi']; omega)

end StrongFace
