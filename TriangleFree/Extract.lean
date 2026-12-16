-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Peel
public import TriangleFree.Collision
public import TriangleFree.SecondCycle
public import TriangleFree.FirstRow
public import TriangleFree.FirstProjection

@[expose] public section

/-! Extract the first cycle from a collision at minimum disagreement.
The abstract trace supplies the turns, the anchor and the order of the
visits. We retain all target faults other than the closing wire. -/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {k : ℕ} {n m : ℕ} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
    {G : Table n m ℝ} {a : Port n m}

theorem Start.link_generic (start : Start W S G A) :
    Generic (Link S G A) (portSign A) W.rev := by
  have eq : Link S G A = tightAt S G A := by
    funext p q
    obtain ⟨v,i⟩ := p
    obtain ⟨u,j⟩ := q
    by_cases h : v = u
    · subst v
      exact propext (by simpa [Link] using (start.turns u i j).symm)
    simp [Link,tightAt,h]
  rw [eq]
  exact start.generic

/-- All the data for the first contraction. The only disagreement
occurs on the closing wire. D records the target ports kept fixed. -/
structure FirstCycle (W : Wires n m) (S : Domain n m) (G : Table n m ℝ)
    (D : Finset (Port n m)) where
  word : Assignment n m
  start : Start W S G word
  k : ℕ
  positive : 0 < k
  C : CycleOdd.Trace W.rev k
  turns : ∀ i, Link S G word (C.left i) (C.right i)
  distinct : ∀ i j, Relation.EqvGen (Link S G word) (C.left i) (C.left j) → i = j
  last : ∀ i, ¬aligned W word (C.right i) ↔ i.val + 1 = k
  targets : otherFaults W word (C.left ⟨0,positive⟩) = D

theorem cycle_of_return (start : Start W S G A)
    (bad : ¬aligned W A a) (leg : Leg W.rev (aligned W A) (Link S G A) a (W.rev a) k) :
    Nonempty (FirstCycle W S G (otherFaults W A a)) := by
  obtain ⟨c⟩ := closed_cycle (b := fun z : Port n m => A z.1 z.2)
    (R := Link S G A) (a := a) W.inv (fun _ _ => Link.symm)
    (fun _ _ => Link.ne) start.link_generic bad leg
  exact ⟨A,start,c.k,c.positive,c.C,c.turns,c.distinct,c.last,by rw [c.first]⟩

variable {F : Table n m ℚ} {π d : Port n m → ℝ} {r : Port n m}

/-- The root may move, but the prices and all other disagreements are
unchanged. No assumption on the number of visits to a gate is needed. -/
theorem first_cycle (ind : IndependentOn Finset.univ d)
    (ready : Ready W S F d A π) (minimal : MinimalFaults W S F d A)
    (exchange : ∀ v, Exchange (S v) (F v))
    {bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2}
    (collision : (network W S (perturb F (d+π)) A r bad).Collision) :
    Nonempty (FirstCycle W S (perturb F (d+π)) (otherFaults W A r)) := by
  obtain ⟨B,a,l,peak,b,same,leg⟩ := closed_return (exchange_perturb F _ exchange)
    ready.peak (fun Y hY => minimal Y π ⟨ready.anti,hY⟩) collision
  have new : Ready W S F d B π := ⟨ready.anti,peak⟩
  rw [← same]
  exact cycle_of_return (new.start exchange ind) b leg

end TriangleFree.Search
