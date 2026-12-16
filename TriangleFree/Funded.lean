-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Stored
public import TriangleFree.FramePrice

@[expose] public section

/-!
Move every live price to the original gates. The frozen charge of
each hidden row stays unchanged. For a live row its full charge is
the common price at its marks, counted just once.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {L : Layout (Port n m)} {S D : Domain n m}
    {G K : Table n m ℝ} {H : Family n m} {p : Port n m → ℝ}

structure Funded (L : Layout (Port n m)) (p : Port n m → ℝ) : Prop where
  legal : L.Legal p
  nonneg : ∀ a, L.marked a → 0 ≤ p a

namespace Stored
variable (B : Stored W D K L S G H)

structure Payment (p : Port n m → ℝ) where
  π : Port n m → ℝ
  anti : ∀ a, π (W.rev a) = -π a
  fee : Row n m → ℝ
  nonneg : ∀ r ∈ H, 0 ≤ fee r
  live : ∀ g ∈ L.groups, ∀ a ∈ g, fee (g.image B.frame.lab) = p a
  fixed : ∀ r ∈ H, (∀ g ∈ L.groups, g.image B.frame.lab ≠ r) → fee r = B.fee r
  full : ∀ v X, priced K H π fee v X =
      priced K H B.π B.fee v X + priceScore p v (B.f v X)
  fiber : ∀ v, FiberMax (D v) (priced K H π fee v) (B.f v) (shift G p v)

theorem fund (positive : Funded L p) : Nonempty (B.Payment p) := by
  obtain ⟨σ,c,skew,nonneg,supp,live,eq⟩ :=
    B.frame.payment B.original positive.legal positive.nonneg
  have full (v X) : priced K H (B.π + σ) (B.fee + c) v X =
      priced K H B.π B.fee v X + priceScore p v (B.f v X) := by
    rw [eq]
    simp only [priced,priceScore,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    abel
  refine ⟨⟨B.π + σ,fun a => by simp only [Pi.add_apply,B.anti,skew,neg_add],B.fee + c,
    fun r hr => add_nonneg (B.nonneg r hr) (nonneg r hr),?_,?_,full,?_⟩⟩
  · intro g hg a ha
    rw [Pi.add_apply,B.idle g hg,zero_add,live g hg a ha]
  · intro r hr off
    have z : c r = 0 := by
      by_contra ne
      obtain ⟨g,hg,h,_⟩ := supp r hr ne
      exact off g hg h
    rw [Pi.add_apply,z,add_zero]
  intro v
  constructor
  · intro X h
    rw [full,shift]
    exact add_le_add_left ((B.fiber v).bound X h) _
  intro U hu
  obtain ⟨X,hx,rfl,hX⟩ := (B.fiber v).attained U hu
  exact ⟨X,hx,rfl,by rw [full,hX]; rfl⟩

namespace Payment
variable {B} (P : B.Payment p) {A : Assignment n m}

theorem lift (top : ∀ v, MaxWord (S v) (shift G p v) (A v)) :
    ∃ Y : Assignment n m,
      (∀ v, MaxWord (D v) (priced K H P.π P.fee v) (Y v)) ∧
      (∀ v, B.f v (Y v) = A v) ∧
      (∀ v, priced K H P.π P.fee v (Y v) = shift G p v (A v)) := by
  have h (v) : MaxWord ((D v).image (B.f v)) (shift G p v) (A v) := by
    rw [← B.dom]
    exact top v
  choose Y best proj score using fun v => (P.fiber v).lift (h v)
  exact ⟨Y,best,proj,score⟩

noncomputable def certificate (top : ∀ v, MaxWord (S v) (shift G p v) (A v)) :
    Certificate W D K H where
  price := P.π
  fee := P.fee
  cap v := shift G p v (A v)
  anti := P.anti
  nonneg := P.nonneg
  localBound v X hx := ((P.fiber v).bound X hx).trans ((top v).2 _
    (by rw [B.dom]; exact Finset.mem_image_of_mem _ hx))

theorem bound (top : ∀ v, MaxWord (S v) (shift G p v) (A v))
    {μ : Table n m ℝ} (law : Admissible W D H μ) :
    expect D μ K ≤ eval A (shift G p) - ∑ r ∈ H, P.fee r :=
  weak_duality (P.certificate top) law

end Payment
end Stored
end TriangleFree.Search
