-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveValue

@[expose] public section

/-!
Between two events the whole maximizing family at a gate consists
of the original maximizers of the same velocity as the current
word. In particular every mark has a single original zero witness
that works even at both endpoints.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
noncomputable section

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {d : Port n m → ℝ} {t : ℝ}

def Vanishing (d : Port n m → ℝ) (t : ℝ) :=
  ∃ p, X.L.marked p ∧ d p < 0 ∧ X.along d t p = 0

def Turning (d : Port n m → ℝ) (t : ℝ) :=
  ∃ v i j, Turn (X.S v) (shift X.G (X.along d t) v) (X.A v) i j ∧
    ¬Turn (X.S v) (X.current v) (X.A v) i j ∧
    0 < rate (fun k => d (v,k)) (X.A v) i + rate (fun k => d (v,k)) (X.A v) j

structure LiveSegment (d : Port n m → ℝ) (t : ℝ) : Prop where
  direction : X.Direction d
  positive : 0 < t
  keep : ∀ s, 0 ≤ s → s ≤ t → Active X.L X.S X.G (X.along d s) X.A X.c
  event : X.Vanishing d t ∨ X.Turning d t

namespace LiveSegment
variable {X} (seg : X.LiveSegment d t)
include seg

theorem descent (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (X.refresh (seg.keep s hs hst)).value = X.value - s :=
  X.along_descent seg.direction _

theorem interval (v : Fin n) (U : Word m) (s : ℝ) (hs : 0 < s) (hst : s < t) :
    MaxWord (X.S v) (shift X.G (X.along d s) v) U ↔
      MaxWord (X.S v) (X.current v) U ∧
      pay (fun i => d (v,i)) U = pay (fun i => d (v,i)) (X.A v) := by
  have h := (seg.keep t seg.positive.le le_rfl).peak v
  rw [X.along_current] at h ⊢
  exact max_motion_interior (X.now.peak v) h hs hst U

theorem retains (v : Fin n) (i j : Fin m) (turn : Turn (X.S v) (X.current v) (X.A v) i j)
    (neutral : rate (fun k => d (v,k)) (X.A v) i + rate (fun k => d (v,k)) (X.A v) j = 0)
    (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Turn (X.S v) (shift X.G (X.along d s) v) (X.A v) i j := by
  have h := (seg.keep s hs hst).peak v
  rw [X.along_current] at h ⊢
  exact neutral_turn (X.now.peak v) turn neutral h

theorem zero_only_down (p : Port n m) (hp : X.L.marked p)
    (s : ℝ) (hs : 0 < s) (zero : X.along d s p = 0) : d p < 0 := by
  have hn := X.now.funds.nonneg p hp
  by_contra! h
  rw [along] at zero
  have initial : X.p p = 0 := by linarith [mul_nonneg hs.le h]
  linarith [mul_pos hs (seg.direction.start p hp initial)]

theorem interior (s : ℝ) (hs : 0 < s) (hst : s < t) :
    (X.refresh (seg.keep s hs.le hst.le)).Positive := by
  intro p hp
  change X.L.marked p at hp
  have hn := (seg.keep s hs.le hst.le).funds.nonneg p hp
  refine hn.lt_of_ne (fun he => ?_)
  have neg := seg.zero_only_down p hp s hs he.symm
  have endp := (seg.keep t seg.positive.le le_rfl).funds.nonneg p hp
  rw [along] at he endp
  linarith [mul_lt_mul_of_neg_right hst neg]

theorem endpoint : X.Vanishing d t ↔
    ¬(X.refresh (seg.keep t seg.positive.le le_rfl)).Positive := by
  constructor
  · rintro ⟨p,hp,_,h⟩ pos
    exact (pos p hp).ne h.symm
  intro no
  by_contra vanish
  apply no
  intro p hp
  refine ((seg.keep t seg.positive.le le_rfl).funds.nonneg p hp).lt_of_ne fun e => ?_
  exact vanish ⟨p,hp,seg.zero_only_down p hp t seg.positive e.symm,e.symm⟩

theorem neutral_at (p : Port n m) (hp : X.L.marked p) (s : ℝ) :
    X.NeutralAt (X.along d s) p := by
  intro on
  obtain ⟨j,turn,eq⟩ := seg.direction.neutral p hp on
  refine ⟨j,turn,?_⟩
  simp only [rate,slope,along,add_sub_cancel_left,mul_assoc,← mul_add]
  rw [show d (p.1,p.2) * directionSign (X.A p.1) p.2 +
    d (p.1,j) * directionSign (X.A p.1) j = 0 from eq,mul_zero]

theorem original_interval (v : Fin n) (U : Word m)
    (old : MaxWord (D v) (X.paid v) U)
    (last : MaxWord (D v) ((X.refresh (seg.keep t seg.positive.le le_rfl)).paid v) U)
    (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    MaxWord (D v) ((X.refresh (seg.keep s hs hst)).paid v) U := by
  refine ⟨old.1,fun Y hy => ?_⟩
  have he := last.2 Y hy
  rw [X.along_paid,X.along_paid] at he ⊢
  rcases le_total (pay (fun i => d (v,i)) (X.B.f v Y))
      (pay (fun i => d (v,i)) (X.B.f v U)) with h | h
  · exact add_le_add (old.2 Y hy) (mul_le_mul_of_nonneg_left h hs)
  linarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

theorem common (p : Port n m) (hp : X.L.marked p) :
    ∃ U, MaxWord (D p.1) (X.paid p.1) U ∧ X.B.f p.1 U p.2 = false ∧
      ∀ s (hs : 0 ≤ s) (hst : s ≤ t),
      MaxWord (D p.1) ((X.refresh (seg.keep s hs hst)).paid p.1) U := by
  obtain ⟨U,old,last,off⟩ :=
    X.common_zero (seg.keep t seg.positive.le le_rfl) p (seg.neutral_at p hp t)
  exact ⟨U,old,off,seg.original_interval p.1 U old last⟩

theorem witnessed (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (X.refresh (seg.keep s hs hst)).Witnessed := by
  intro p hp
  obtain ⟨U,_,off,best⟩ := seg.common p hp
  exact ⟨U,best s hs hst,off⟩

end LiveSegment
end
end TriangleFree.Search.Position
