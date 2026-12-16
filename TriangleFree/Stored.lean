-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StartFrame
public import TriangleFree.UpdateFrame
public import TriangleFree.BalancedLift
public import TriangleFree.Freeze

@[expose] public section

/-!
Each stored table is a maximum over the original gate with the frozen
prices and fees. A live row carries no frozen charge of its own. Its
current charge can therefore be changed, including back to zero.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {L : Layout (Port n m)} {S D : Domain n m}
    {G K : Table n m ℝ} {H : Family n m}

structure Stored (W : Wires n m) (D : Domain n m) (K : Table n m ℝ)
    (L : Layout (Port n m)) (S : Domain n m) (G : Table n m ℝ) (H : Family n m) where
  f : Layout.MapAt n m
  frame : Layout.Frame W H L f
  original : Layout.Preserved W L f
  dom : ∀ v, S v = (D v).image (f v)
  π : Port n m → ℝ
  anti : ∀ p, π (W.rev p) = -π p
  fee : Row n m → ℝ
  nonneg : ∀ r ∈ H, 0 ≤ fee r
  idle : ∀ g ∈ L.groups, fee (g.image frame.lab) = 0
  fiber : ∀ v, FiberMax (D v) (priced K H π fee v) (f v) (G v)
  exchange : ∀ v, Exchange (S v) (G v)
  regular : L.Regular S G

namespace Stored
variable (B : Stored W D K L S G H)

def start (W : Wires n m) (D : Domain n m) (F : Table n m ℚ)
    (d : Port n m → ℝ) (ind : IndependentOn Finset.univ d)
    (ex : ∀ v, Exchange (D v) (F v)) :
    Stored W D (perturb F d) (blank W) D (perturb F d) ∅ where
  f _ := id
  frame := Layout.startFrame W
  original := Layout.preserved_start W
  dom _ := by simp
  π := 0
  anti := by simp
  fee := 0
  nonneg := by simp
  idle := by simp
  fiber v := by
    constructor
    · intro X _
      simp [priced,priceScore]
    intro X h
    rw [Finset.image_id] at h
    exact ⟨X,h,rfl,by simp [priced,priceScore]⟩
  exchange := exchange_perturb _ _ ex
  regular := seed W D F ind

include B in
theorem rows : ValidRows W H := B.frame.hist.valid.1

theorem frame_inj {g h} (hg : g ∈ L.groups) (hh : h ∈ L.groups)
    (eq : g.image B.frame.lab = h.image B.frame.lab) : g = h := by
  by_contra ne
  obtain ⟨p,hp⟩ := L.present g hg
  have mem := Finset.mem_image_of_mem B.frame.lab hp
  rw [eq] at mem
  obtain ⟨q,hq,e⟩ := Finset.mem_image.mp mem
  have same := B.frame.inj q p (L.live_mark hh hq) (L.live_mark hg hp) e
  exact Finset.disjoint_left.mp (L.apart _ hg _ hh ne) hp (same ▸ hq)

include B in
theorem upper {p : Port n m → ℝ} (legal : L.Legal p) :
    L.Regular S (shift G p) := Layout.regular_shift B.regular legal

end Stored
end TriangleFree.Search
