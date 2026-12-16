-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAuxStat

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

def deltaStat (a : Bool) (q : ℚ) : ℚ := (if a then -1 else 1) * |q|

theorem delta_eq {v : Fin n} (c : G.Completed M ∅ {v} x z) (ok : G.Admissible M z)
    (b : Bool) (j : Fin (m+2)) :
    R.stat x deltaStat b v j =
      bit (starSlots (answer x v) b j) - bit (G.slots (G.double M) b v j) := by
  have hv : v ∈ G.centers M (reported x) ∅ {v} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  have sz := R.size c ok hv b j
  by_cases eq : G.slots (G.double M) b v j = starSlots (answer x v) b j
  · simp [stat,deltaStat,sz.2 eq,eq]
  rcases sz.1 eq with h|h <;> unfold stat <;> rw [h] <;>
    cases e : G.slots (G.double M) b v j <;> cases f : starSlots (answer x v) b j <;>
    simp [e,f,deltaStat,bit] at eq ⊢

theorem delta_first {v : Fin n} (c : G.Completed M ∅ {v} x z) (ok : G.Admissible M z) :
    (∑ i : Fin m, R.stat x deltaStat false v (Fin.castAdd 2 i)) =
      G.degree (reported x) v - G.degree M v := by
  have hv : v ∈ G.centers M (reported x) ∅ {v} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  rw [degree,degree,value,value,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [R.delta_eq c ok,G.star_new (c.coherence ok) c.legal (answer_mem (c.queried hv)),G.star_old]
  by_cases hit : (G.edge i).1 = v ∨ (G.edge i).2 = v <;> simp [hit,incidence]

theorem delta_total (hm : G.Feasible M) {v : Fin n} (c : G.Completed M ∅ {v} x z)
    (ok : G.Admissible M z) (b : Bool) : (∑ j, R.stat x deltaStat b v j) = 0 := by
  have hv : v ∈ G.centers M (reported x) ∅ {v} :=
    mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  simp only [R.delta_eq c ok, sum_sub_distrib]
  have count (X : Word (m+2)) : (∑ j, bit (X j)) =
      ((univ.filter fun j => X j = true).card : ℚ) := by simp [bit]
  rw [count,count,G.star_old_two hm,G.star_new_two c.legal (answer_mem (c.queried hv)),sub_self]

theorem physical_unit (stars : R.OpenStars D firstIncidence Z) (q : Fin (n+n))
    (c : G.Completed M ∅ {Layout.site q} x z) (ok : G.Admissible M z)
    (j : Fin (Fintype.card (D.doubled G).Pin)) :
    let a := (R.extendRouting D source send firstSignal firstIncidence).signal x
      ((D.doubled G).sitePin q j)
    a ≠ 0 → |a| = 1 := by
  obtain ⟨p,rfl⟩ := (D.doubled G).pinNumber.surjective j
  rw [R.signal_site]
  split
  next loc =>
    rcases p with ⟨i|i,j⟩
    · let p : D.Pin := ⟨i,j⟩
      change (D.outlet p).map (Fin.castAdd n) = some q at loc
      cases h : D.outlet p with
      | none => simp [h] at loc
      | some v =>
        rw [h,Option.map_some,Option.some.injEq] at loc
        subst q
        rw [Layout.site,Fin.addCases_left] at c
        exact stars.unit c ok p h
    let p : (auxiliary G).Pin := ⟨i,j⟩
    change (auxiliary G).outlet p = some q at loc
    rw [G.aux_outlet,Option.some.injEq] at loc
    subst q
    rw [G.aux_site] at c
    have hv : (G.auxData p).2.1 ∈ G.centers M (reported x) ∅ {(G.auxData p).2.1} :=
      mem_union_left _ (mem_union_right _ (mem_singleton_self _))
    let S := R.signs x (G.auxData p).2.1 (G.auxData p).1 (G.auxData p).2.2
    change (S : ℚ) ≠ 0 → |(S : ℚ)| = 1
    have sz := R.size c ok hv (G.auxData p).1 (G.auxData p).2.2
    by_cases h : G.slots (G.double M) (G.auxData p).1 (G.auxData p).2.1 (G.auxData p).2.2 =
        starSlots (answer x (G.auxData p).2.1) (G.auxData p).1 (G.auxData p).2.2
    · simp [S,sz.2 h]
    rcases sz.1 h with a|a <;> simp [S,a]
  simp

end TurnRule
end TriangleFree.Graph
