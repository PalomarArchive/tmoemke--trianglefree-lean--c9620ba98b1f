-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAuxSum

@[expose] public section

namespace TriangleFree.Graph
open Wiring Wiring.Panel Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {x y z : Transcript n m}
    {U V : Finset (Fin n)}
variable {G} (D : Panel n)
open Wiring.Panel.Routing

namespace TurnRule
variable (R : G.TurnRule M)
    (source : D.Pin → D.I) (send : D.I → D.I → Transcript n m → ℚ)
    (firstSignal firstIncidence : Transcript n m → D.Pin → ℚ)
    {w : Vec m} (L : D.Layout G w) (Z : D.State)
open Query

theorem site_sum (x : Transcript n m) (q : Fin (n+n))
    (φ : Bool → ℚ → ℚ) (zero : ∀ a, φ a 0 = 0) :
    (∑ j, φ (D.reference G M Z (physical D G q) j)
      ((R.extendRouting D source send firstSignal firstIncidence).signal x ⟨physical D G q,j⟩)) =
    ∑ p : (D.doubled G).Pin, if (D.doubled G).outlet p = some q then
      φ ((D.doubled G).pinBit (D.mirror G M Z) p) (R.outerSignal D firstIncidence x p)
      else 0 := by
  let Q := D.doubled G
  let P := R.extendRouting D source send firstSignal firstIncidence
  let f := fun j => φ (Q.siteWord (D.mirror G M Z) q j) (P.signal x (Q.sitePin q j))
  change (∑ j, f j) = _
  rw [← Equiv.sum_comp Q.pinNumber f]
  apply sum_congr rfl
  intro p _
  unfold f P Q
  rw [siteWord_pin,R.signal_site]
  split <;> simp [zero]

theorem doubled_sum (f : (D.doubled G).Pin → ℚ) :
    (∑ p, f p) = (∑ p : D.Pin, f ⟨.inl p.1,p.2⟩) +
      (∑ p : (auxiliary G).Pin, f ⟨.inr p.1,p.2⟩) := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sigma]
  change (∑ i : D.I ⊕ (auxiliary G).I, ∑ j : Fin ((D.doubled G).cell i).width, f ⟨i,j⟩) = _
  rw [Fintype.sum_sum_type]
  rfl

noncomputable def stat (x : Transcript n m) (φ : Bool → ℚ → ℚ) (b : Bool) (v : Fin n)
    (j : Fin (m+2)) : ℚ := φ (G.slots (G.double M) b v j) (R.signs x v b j)

theorem site_total {v : Fin n} (c : G.Completed M ∅ {v} x z) (ok : G.Admissible M z)
    (b : Bool) (φ : Bool → ℚ → ℚ) (zero : ∀ a, φ a 0 = 0)
    (firstStat : (∑ p ∈ univ.filter (fun p : D.Pin => D.outlet p = some v),
      φ (D.pinBit Z p) (firstIncidence x p)) =
      ∑ i : Fin m, R.stat x φ false v (Fin.castAdd 2 i)) :
    (∑ j, φ (D.reference G M Z (physical D G (twinSite b v)) j)
      ((R.extendRouting D source send firstSignal firstIncidence).signal x
        ⟨physical D G (twinSite b v),j⟩)) =
    ∑ j, R.stat x φ b v j := by
  have hv : v ∈ G.centers M (reported x) ∅ {v} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  have off (i : Fin m) (miss : ¬ ((G.edge i).1 = v ∨ (G.edge i).2 = v)) :
      R.stat x φ b v (Fin.castAdd 2 i) = 0 := by
    have eq : G.slots (G.double M) b v (Fin.castAdd 2 i) =
        starSlots (answer x v) b (Fin.castAdd 2 i) := by
      rw [G.slots_ordinary,starSlots_ordinary]
      cases b
      · simp [miss]; exact fun h => miss (c.legal.1.incident v _ (answer_mem (c.queried hv)) i h)
      simp [miss]; exact fun h => miss (c.legal.2.incident v _ (answer_mem (c.queried hv)) i h)
    simp only [stat,(R.size c ok hv b _).2 eq,Int.cast_zero,zero]
  rw [R.site_sum D source send firstSignal firstIncidence Z x _ φ zero, doubled_sum]
  have aux := G.aux_sum v b (R.stat x φ b v) off
  rw [Fin.sum_univ_add (R.stat x φ b v)]
  let A := ∑ i : Fin m, R.stat x φ false v (Fin.castAdd 2 i)
  have total : (if b then 0 else A) + (∑ p : (auxiliary G).Pin,
      if (auxiliary G).outlet p = some (twinSite b v) then R.stat x φ b v (G.auxData p).2.2
      else 0) = (∑ i : Fin m, R.stat x φ b v (Fin.castAdd 2 i)) +
        ∑ t : Fin 2, R.stat x φ b v (Fin.natAdd m t) := by
    rw [aux]
    cases b <;> simp [A]
  refine Eq.trans ?_ total
  congr 1
  · unfold A
    rw [← firstStat,sum_filter,ite_zero_sum]
    apply sum_congr rfl
    intro p _
    change (if (D.outlet p).map (Fin.castAdd n) = some (twinSite b v) then
      φ (D.pinBit Z p) (firstIncidence x p) else 0) = _
    cases h : D.outlet p <;> cases b <;> simp [twinSite,Fin.ext_iff]
    omega
  apply sum_congr rfl
  intro p _
  change (if (auxiliary G).outlet p = some (twinSite b v) then
    φ ((auxiliary G).pinBit (auxiliaryState G M) p) (R.auxIncidence x p) else 0) = _
  rw [G.aux_bit]
  split
  next h =>
    obtain ⟨e,f⟩ := (G.aux_at p b v).mp h
    rw [auxIncidence,e,f]
    rfl
  rfl

end TurnRule
end TriangleFree.Graph
