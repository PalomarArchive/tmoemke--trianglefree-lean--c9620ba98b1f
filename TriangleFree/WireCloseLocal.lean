-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireCloseLocalBalance

@[expose] public section

namespace TriangleFree.Wiring.Panel.Charts
open Finset Graph TriangleFree.Dual
open scoped Classical
variable {n m k : ℕ} {P : Panel k} {G : Graph n m} {M : Word m} {w : Vec m}
  {D : P.Charts G M w} {X : P.State} {v : P.I} {x : Transcript n m}

def toggled (D : P.Charts G M w) (X : P.State) (v : P.I) (x : Transcript n m) :
    Word (P.cell v).width :=
  fun i => if D.signal v x ⟨v,i⟩ = 0 then X v i else !(X v i)

theorem toggled_size (unit : ∀ i, D.signal v x ⟨v,i⟩ ≠ 0 → |D.signal v x ⟨v,i⟩| = 1)
    (X : P.State) (i : Fin (P.cell v).width) :
    |D.signal v x ⟨v,i⟩| = |diff (X v) (D.toggled X v x) i| := by
  by_cases h : D.signal v x ⟨v,i⟩ = 0
  · simp [toggled,diff,h]
  rw [unit i h,diff,toggled,ite_eq_right h]
  cases X v i <;> norm_num [bit]

/-- At a fully read zero-priced site, it suffices to check unit changes
and equal numbers of additions and removals. Consistency forces balance
of the signed incidences and freezes the unused coordinates. -/
theorem Consistent.two_local (ok : D.Consistent) (permit : Fin (P.cell v).width → Prop)
    (dom : (P.cell v).S = twoWords permit) (price : ∀ Y, (P.cell v).F Y = 0)
    (live : ∀ i, P.mate ⟨v,i⟩ ≠ ⟨v,i⟩ → permit i)
    (ref : X v ∈ (P.cell v).S)
    (seen : ∀ i, D.see v ⟨v,i⟩) (self : ∀ i, D.reader ⟨v,i⟩ = v)
    (unit : ∀ x, D.Valid v x → ∀ i, D.signal v x ⟨v,i⟩ ≠ 0 → |D.signal v x ⟨v,i⟩| = 1)
    (net : ∀ x, D.Valid v x → (∑ i, sign (X v) i * |D.signal v x ⟨v,i⟩|) = 0)
    (pay : ∀ x, D.Valid v x → D.credit v x ≤ 0) : D.Local X v := by
  rw [dom,two_iff] at ref
  refine .two seen permit (fun Y => by rw [dom,mem_twoWords]) 0
    (fun Y => by simp [price,value]) (D.toggled X v) ?_
    (fun _ hx => ok.balance self hx) (fun x hx => toggled_size (unit x hx) X) ?_
  · intro y hy
    rw [dom,two_iff]
    constructor
    · intro i active
      by_cases fixed : P.mate ⟨v,i⟩ = ⟨v,i⟩
      · apply ref.1 i
        simpa only [toggled,ok.fixed hy (self i) fixed,↓reduceIte] using active
      exact live _ fixed
    have eq (i) :
        sign (X v) i * |D.signal v y ⟨v,i⟩| = bit (D.toggled X v y i) - bit (X v i) :=
      change_abs (X v) i _ (toggled_size (unit y hy) X i)
    have count := net y hy
    rw [sum_congr rfl fun i _ => eq i,sum_sub_distrib,ref.2] at count
    exact sub_eq_zero.mp count
  · intro y hy
    simpa only [price,sub_self] using pay y hy

variable {Q : Panel k} {R : Q.close.Charts G M w} {A : Q.close.State}

theorem Consistent.physical_local (ok : R.Consistent) (i : Fin k)
    (ref : Q.close.Valid A) (seen : ∀ j, R.see (.inr i) (Q.sitePin i j))
    (self : ∀ j, R.reader (Q.sitePin i j) = .inr i)
    (unit : ∀ y, R.Valid (.inr i) y → ∀ j,
      R.signal (.inr i) y (Q.sitePin i j) ≠ 0 → |R.signal (.inr i) y (Q.sitePin i j)| = 1)
    (net : ∀ y, R.Valid (.inr i) y →
      (∑ j, sign (A (.inr i)) j * |R.signal (.inr i) y (Q.sitePin i j)|) = 0)
    (pay : ∀ y, R.Valid (.inr i) y → R.credit (.inr i) y ≤ 0) : R.Local A (.inr i) := by
  refine ok.two_local (Q.acceptsPin i) rfl ?_ ?_ (ref.1 _) seen self unit net pay
  · intro Y
    change value (0 : Vec (Fintype.card Q.Pin)) Y = 0
    simp [value]
  · intro j h
    change Fin (Fintype.card Q.Pin) at j
    by_contra off
    exact h ((Q.closeMate_site i j).trans (ite_eq_right off))

end TriangleFree.Wiring.Panel.Charts
