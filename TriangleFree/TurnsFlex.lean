-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Turns
public import TriangleFree.DualRows

@[expose] public section

/-!
Expose the children of a site at a real gate and the side arguments
entering the path to the top. The exposed table has exchange *before*
the path fees are added. No such assumption is made on the table with fees.
-/
namespace TriangleFree.Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]

variable {m d : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}
  {X Y : Word m} {i j k : Fin m} {C : Finset (Fin m)}

/-- In characteristic two a flip counts precisely the two incidences in the test. -/
theorem parity_flip (C : Finset (Fin m)) (X : Word m) (hne : i ≠ k) :
    parity C (flip X i k) = parity C X +
      ((if i ∈ C then 1 else 0) + (if k ∈ C then 1 else 0)) := by
  have aux (r : Fin m) :
      (if flip X i k r then (1 : ZMod 2) else 0) = (if X r then 1 else 0) +
        ((if r = i then 1 else 0) + (if r = k then 1 else 0)) := by
    by_cases hi : r = i
    · subst r
      cases h : X i <;> simp [flip, hne, h]; decide
    by_cases hk : r = k
    · subst r
      cases h : X k <;> simp [flip, hne.symm, h]; decide
    simp [flip, hi, hk]
  simp [parity, aux, Finset.sum_add_distrib]

/-- The bit at one site, expressed in the exposed coordinates. -/
def siteBit (P : Fin d → Finset (Fin m)) (b : Word d) (X : Word m) (t : Fin d) : ZMod 2 :=
  (if b t then 1 else 0) + parity (P t) X

def withFees (F : Word m → 𝕂) (P : Fin d → Finset (Fin m)) (b : Word d)
    (a : Prices 𝕂 d) (X : Word m) : 𝕂 :=
  F X + ∑ t, a t * (siteBit P b X t).val

variable {P : Fin d → Finset (Fin m)} {b : Word d} {a : Prices 𝕂 d} {p q t : Fin d}

theorem siteBit_flip (P : Fin d → Finset (Fin m)) (b : Word d) (X : Word m)
    (t : Fin d) (hne : i ≠ k) :
    siteBit P b (flip X i k) t = siteBit P b X t +
      ((if i ∈ P t then 1 else 0) + (if k ∈ P t then 1 else 0)) := by
  simp only [siteBit, parity_flip _ _ hne, add_assoc]

theorem siteBit_keep (b : Word d) (X : Word m) (hne : i ≠ k)
    (he : i ∈ P t ↔ k ∈ P t) : siteBit P b (flip X i k) t = siteBit P b X t := by
  simp only [siteBit_flip _ _ _ _ hne, he]
  split <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- Total gain in fees at a site on exchanging the two positions of X and Y. -/
def feeGain (P : Fin d → Finset (Fin m)) (b : Word d) (a : Prices 𝕂 d)
    (X Y : Word m) (i k : Fin m) (t : Fin d) : 𝕂 :=
  a t * (siteBit P b (flip X i k) t).val + a t * (siteBit P b (flip Y i k) t).val -
    (a t * (siteBit P b X t).val + a t * (siteBit P b Y t).val)

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem feeGain_zero (b : Word d) (a : Prices 𝕂 d) (X Y : Word m) (hne : i ≠ k)
    (he : i ∈ P t ↔ k ∈ P t) : feeGain P b a X Y i k t = 0 := by
  simp [feeGain, siteBit_keep b X hne he, siteBit_keep b Y hne he]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
theorem feeGain_both_zero (hne : i ≠ k) (hi : i ∈ P t) (hk : k ∉ P t)
    (hx : siteBit P b X t = 0) (hy : siteBit P b Y t = 0) (a : Prices 𝕂 d) :
    feeGain P b a X Y i k t = 2 * a t := by
  simp [feeGain, siteBit_flip _ _ _ _ hne, hi, hk, hx, hy, two_mul, ZMod.val_one]

theorem feeGain_reference (hne : i ≠ k) (hi : i ∈ P t) (ha : 0 ≤ a t)
    (hy : a t = 0 ∨ siteBit P b Y t = 0) (X : Word m) :
    0 ≤ feeGain P b a X Y i k t := by
  by_cases hk : k ∈ P t
  · rw [feeGain_zero b a X Y hne (iff_of_true hi hk)]
  rcases hy with he | he
  · simp [feeGain, he]
  rcases result_zero_or_one (siteBit P b X t) with hx | hx
  · rw [feeGain_both_zero hne hi hk hx he]
    exact mul_nonneg (by norm_num) ha
  · simp [feeGain, siteBit_flip _ _ _ _ hne, hi, hk, he, hx,
      show (1 : ZMod 2) + 1 = 0 by decide]

/-- An exchange before adding fees cannot increase their total on two maximizers.
Equality certifies tightness for both flips. -/
theorem fee_exchange (h : Exchange S F) (hx : MaxWord S (withFees F P b a) X)
    (hy : MaxWord S (withFees F P b a) Y) (hi : X i ≠ Y i) :
    ∃ k, i ≠ k ∧ X k ≠ Y k ∧ (∑ t, feeGain P b a X Y i k t) ≤ 0 ∧
      (0 ≤ ∑ t, feeGain P b a X Y i k t →
        Turn S (withFees F P b a) X i k ∧ Turn S (withFees F P b a) Y i k) := by
  obtain ⟨k, hki, hk, ha, hb, score⟩ := h X hx.1 Y hy.1 i hi
  refine ⟨k, hki.symm, hk, ?_, ?_⟩
  · have u := hx.2 _ ha
    have v := hy.2 _ hb
    unfold withFees at u v
    simp only [feeGain, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  · intro hn
    simp only [feeGain, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hn
    have u := hx.2 _ ha
    have v := hy.2 _ hb
    unfold withFees at u v
    refine ⟨⟨hki.symm, ha, fun Z hz => (hx.2 Z hz).trans ?_⟩,
      hki.symm, hb, fun Z hz => (hy.2 Z hz).trans ?_⟩ <;> unfold withFees <;> linarith

/-- If all charged ancestors are zero in the reference, exchange must use the
other child of the bottom site. The reference may differ anywhere else. -/
theorem path_exchange (h : Exchange S F) (hp : P p = {i, j})
    (path : ∀ t, i ∈ P t ∧ j ∈ P t) (ha : ∀ t, 0 ≤ a t) (pos : 0 < a p)
    (hx : MaxWord S (withFees F P b a) X) (hz : siteBit P b X p = 0)
    (hy : MaxWord S (withFees F P b a) Y) (ref : ∀ t, 0 < a t → siteBit P b Y t = 0)
    (hi : X i ≠ Y i) :
    Turn S (withFees F P b a) X i j ∧ Turn S (withFees F P b a) Y i j := by
  obtain ⟨k, hne, _, hle, ht⟩ := fee_exchange h hx hy hi
  have hn (t : Fin d) : 0 ≤ feeGain P b a X Y i k t := by
    refine feeGain_reference hne (path t).1 (ha t) ?_ X
    exact (ha t).eq_or_lt.imp Eq.symm (ref t)
  have he : k = j := by
    by_contra hk
    have hk' : k ∉ P p := by simp [hp, hne.symm, hk]
    have hlt : 0 < ∑ t, feeGain P b a X Y i k t := by
      refine Finset.sum_pos' (fun t _ => hn t) ⟨p, Finset.mem_univ _, ?_⟩
      rw [feeGain_both_zero hne (path p).1 hk' hz (ref p pos)]
      exact mul_pos (by norm_num) pos
    exact hlt.not_ge hle
  subst k
  exact ht (Finset.sum_nonneg fun t _ => hn t)

/-- References with either orientation give flexibility for *every* tight lift. -/
theorem path_flexibility (h : Exchange S F) (hp : P p = {i, j})
    (path : ∀ t, i ∈ P t ∧ j ∈ P t) (ha : ∀ t, 0 ≤ a t) (pos : 0 < a p)
    (refs : ∀ r : Bool, ∃ Y, MaxWord S (withFees F P b a) Y ∧ Y i = r ∧
      ∀ t, 0 < a t → siteBit P b Y t = 0)
    (hx : MaxWord S (withFees F P b a) X) (hz : siteBit P b X p = 0) :
    Turn S (withFees F P b a) X i j := by
  obtain ⟨Y, hy, hi, ref⟩ := refs (!(X i))
  exact (path_exchange h hp path ha pos hx hz hy ref (by simp [hi])).1

/-- An exposed site disjoint from the chosen one loses at most twice its fee.
For a positive fee the bound is sharp only if both initial bits were one. -/
theorem feeGain_loss (hne : i ≠ k) (hi : i ∉ P t) (hk : k ∈ P t)
    (ha : 0 < a t) (b : Word d) (X Y : Word m) :
    -(2 * a t) ≤ feeGain P b a X Y i k t ∧
    (feeGain P b a X Y i k t ≤ -(2 * a t) →
      siteBit P b X t = 1 ∧ siteBit P b Y t = 1) := by
  rcases result_zero_or_one (siteBit P b X t) with hx | hx <;>
    rcases result_zero_or_one (siteBit P b Y t) with hy | hy <;>
    simp [feeGain, siteBit_flip _ _ _ _ hne, hi, hk, hx, hy,
      show (1 : ZMod 2) + 1 = 0 by decide,
      ZMod.val_one] <;> first | constructor <;> linarith | linarith

/-- For disjoint exposed tests, changing a child of a zero site either
reverses that site alone or certifies a tight move to a site selected in
both lifts. The other fees need only be bounded by the fee at p. -/
theorem disjoint_exchange (h : Exchange S F) (hp : P p = {i, j})
    (disj : ∀ s t, s ≠ t → Disjoint (P s) (P t))
    (ha : ∀ t, 0 < a t ∧ a t ≤ a p)
    (hx : MaxWord S (withFees F P b a) X) (hz : siteBit P b X p = 0)
    (hy : MaxWord S (withFees F P b a) Y) (hz' : siteBit P b Y p = 0)
    (hi : X i ≠ Y i) :
    (Turn S (withFees F P b a) X i j ∧ Turn S (withFees F P b a) Y i j) ∨
    ∃ q k, q ≠ p ∧ k ∈ P q ∧ siteBit P b X q = 1 ∧ siteBit P b Y q = 1 ∧
      a q = a p ∧ Turn S (withFees F P b a) X i k ∧ Turn S (withFees F P b a) Y i k := by
  obtain ⟨k, hne, _, hle, ht⟩ := fee_exchange h hx hy hi
  have hip : i ∈ P p := by simp [hp]
  have hi' (t) (htp : t ≠ p) : i ∉ P t :=
    Finset.disjoint_left.mp (disj _ _ (Ne.symm htp)) hip
  by_cases hk : k ∈ P p
  · have he : k = j := by simpa [hp, hne.symm] using hk
    subst k
    left
    apply ht
    apply le_of_eq
    symm
    refine Finset.sum_eq_zero fun t _ => feeGain_zero _ _ _ _ hne ?_
    by_cases htp : t = p
    · subst t; exact iff_of_true hip hk
    exact iff_of_false (hi' t htp) (Finset.disjoint_left.mp (disj _ _ (Ne.symm htp)) hk)
  right
  have gp := feeGain_both_zero hne hip hk hz hz' a
  have hq : ∃ q, k ∈ P q := by
    by_contra hn
    have eq : ∑ t, feeGain P b a X Y i k t = feeGain P b a X Y i k p := by
      refine Finset.sum_eq_single p ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro t _ htp
      exact feeGain_zero _ _ _ _ hne (iff_of_false (hi' _ htp) (fun h => hn ⟨_,h⟩))
    linarith [(ha p).1]
  obtain ⟨q, hq⟩ := hq
  have hqp : q ≠ p := fun e => hk (e ▸ hq)
  have he : ∑ t, feeGain P b a X Y i k t =
      feeGain P b a X Y i k p + feeGain P b a X Y i k q := by
    calc
      _ = ∑ t ∈ ({p,q} : Finset _), feeGain P b a X Y i k t := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro t _ ht'
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht'
        exact feeGain_zero _ _ _ _ hne (iff_of_false (hi' _ ht'.1)
          (Finset.disjoint_left.mp (disj _ _ (Ne.symm ht'.2)) hq))
      _ = _ := by simp [hqp.symm]
  obtain ⟨lo, eq⟩ := feeGain_loss hne (hi' q hqp) hq (ha q).1 b X Y
  have upper := (ha q).2
  obtain ⟨ex,ey⟩ := eq (by linarith)
  exact ⟨q, k, hqp, hq, ex, ey, by linarith, ht (by linarith)⟩

/-- A projected move from the zero mark p to a selected mark q. All
unprojected coordinates and all the other exposed marks stay fixed. -/
def MarkMove (S : Finset (Word m)) (F : Word m → 𝕂) (P : Fin d → Finset (Fin m))
    (b : Word d) (X : Word m) (p q : Fin d) : Prop :=
  p ≠ q ∧ siteBit P b X p = 0 ∧ siteBit P b X q = 1 ∧
  ∃ Z, MaxWord S F Z ∧ siteBit P b Z p = 1 ∧ siteBit P b Z q = 0 ∧
    (∀ t, t ≠ p → t ≠ q → siteBit P b Z t = siteBit P b X t) ∧
    (∀ r, (∀ t, r ∉ P t) → Z r = X r)

/-- At a sink the reversal works starting from any tight lift, even if
the witness for the other orientation has different exterior values. -/
theorem sink_flexibility (h : Exchange S F) (hp : P p = {i, j})
    (disj : ∀ s t, s ≠ t → Disjoint (P s) (P t))
    (ha : ∀ t, 0 < a t ∧ a t ≤ a p)
    (hx : MaxWord S (withFees F P b a) X) (hz : siteBit P b X p = 0)
    (hy : MaxWord S (withFees F P b a) Y) (hz' : siteBit P b Y p = 0)
    (hi : X i ≠ Y i)
    (sink : ∀ q, ¬ MarkMove S (withFees F P b a) P b X p q) :
    Turn S (withFees F P b a) X i j := by
  rcases disjoint_exchange h hp disj ha hx hz hy hz' hi with ht | hq
  · exact ht.1
  obtain ⟨q, k, hqp, hk, hq, _, _, ht, _⟩ := hq
  have hip : i ∈ P p := by simp [hp]
  have hi' (t) (htp : t ≠ p) : i ∉ P t :=
    Finset.disjoint_left.mp (disj _ _ htp.symm) hip
  have hk' (t) (htq : t ≠ q) : k ∉ P t :=
    Finset.disjoint_left.mp (disj _ _ htq.symm) hk
  exfalso
  refine sink q ⟨hqp.symm, hz, hq, _, ht.2, ?_, ?_, ?_, ?_⟩
  · simp [siteBit_flip _ _ _ _ ht.1, hip, hk' p hqp.symm, hz]
  · simp [siteBit_flip _ _ _ _ ht.1, hi' q hqp, hk, hq,
      show (1 : ZMod 2) + 1 = 0 by decide]
  · exact fun t htp htq => siteBit_keep _ _ ht.1 (iff_of_false (hi' t htp) (hk' t htq))
  · intro r hr
    have ri : r ≠ i := fun e => hr p (e.symm ▸ hip)
    have rk : r ≠ k := fun e => hr q (e.symm ▸ hk)
    simp [flip, ri, rk]

end TriangleFree.Dual
