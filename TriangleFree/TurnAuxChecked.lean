-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAuxPhysical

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

theorem extended_checked (hm : G.Feasible M)
    (pairs : OpenPair D source firstSignal firstIncidence L M)
    (reverse : ∀ z, G.Admissible M z → ∀ i j x y,
      G.Completed M (L.B i) (L.C i) x z → G.Completed M (L.B j) (L.C j) y z →
      send i j x = -send j i y)
    (stars : R.OpenStars D firstIncidence Z)
    (localData : ∀ i, ((R.extendRouting D source send firstSignal firstIncidence).charts L M).Local
      (D.reference G M Z) (first G i))
    (split : ∀ i, ((R.extendRouting D source send firstSignal firstIncidence).charts L M).Flow
      (first G i)) :
    (R.extendRouting D source send firstSignal firstIncidence).Checked L M Z := by
  have site (q : Fin (n+n)) : ∃ (b : Bool) (v : Fin n), q = twinSite b v := by
    refine Fin.addCases (fun v => ?_) (fun v => ?_) q
    · exact ⟨false,v,rfl⟩
    exact ⟨true,v,rfl⟩
  have original (b : Bool) (v : Fin n) : Layout.site (twinSite b v) = v := by
    cases b <;> simp only [twinSite,Layout.site,ite_false,ite_true,Bool.false_eq_true,
      Fin.addCases_left,Fin.addCases_right,id_eq]
  refine ⟨R.extended_compatible D source send firstSignal firstIncidence L pairs reverse,
    localData,split,R.auxiliary_balance D source send firstSignal firstIncidence L,?_,?_,?_⟩
  · intro q x valid
    obtain ⟨b,v,rfl⟩ := site q
    obtain ⟨z,ok,c⟩ := valid
    change G.Completed M ∅ {Layout.site (twinSite b v)} x z at c
    rw [original] at c
    have hv : v ∈ G.centers M (reported x) ∅ {v} :=
      mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    refine (R.site_total D source send firstSignal firstIncidence Z c ok b (fun _ s => s)
      (fun _ => rfl) (stars.balanced c ok)).trans ?_
    simp only [stat,← Int.cast_sum,R.balanced c ok hv b,Int.cast_zero]
  · intro q x valid j
    obtain ⟨z,ok,c⟩ := valid
    exact R.physical_unit D source send firstSignal firstIncidence Z stars q c ok j
  intro q x valid
  obtain ⟨b,v,rfl⟩ := site q
  obtain ⟨z,ok,c⟩ := valid
  change G.Completed M ∅ {Layout.site (twinSite b v)} x z at c
  rw [original] at c
  exact (R.site_total D source send firstSignal firstIncidence Z c ok b deltaStat
    (by simp [deltaStat]) ((stars.changes c ok).trans (R.delta_first c ok).symm)).trans
      (R.delta_total hm c ok b)

end TurnRule
end TriangleFree.Graph
