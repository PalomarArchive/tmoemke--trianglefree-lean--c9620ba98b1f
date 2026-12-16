-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RealTurns
public import TriangleFree.ProjectChanges
public import TriangleFree.Absorption
public import TriangleFree.Frame

@[expose] public section

/-!
The backwards argument on actual gate tables. At every absorbed center
the survivor changes are balanced by two integral changes on the cycle.
The reference turns let us correct all cycle wires at zero cost.
-/
namespace TriangleFree.Search.Layout
open TriangleFree.Dual

variable {P : Type*} (L : Layout P)

theorem balanced_real (z : P ⊕ P → ℤ) (center : L.Centered (fun p => z (.inr p)))
    (bal : ∀ p, z p = z (L.mate p)) : L.Balanced (fun p => z (.inl p)) := by
  constructor
  · intro p
    by_cases h : L.marked p
    · rw [L.marked_fixed h]
    simpa [mate,h] using bal (.inl p)
  intro g hg
  refine Eq.trans ?_ (center.1 g hg)
  exact Finset.sum_congr rfl fun p hp => by
    simpa [mate,show L.marked p from ⟨g,hg,hp⟩] using bal (.inl p)

namespace Round

variable {n m k : ℕ} {S : Domain n m} {G : Table n m ℝ} {A : Assignment n m}
    {L : Layout (Port n m)} (T : L.Round k) {c : Port n m → Bool}

def Certified (A : Assignment n m) (S : Domain n m) (G : Table n m ℝ)
    (c : Port n m → Bool) :=
  ∀ i, L.Whole (neutral S G) (T.C.pivot (directions A c) i)

theorem certify (peak : ∀ v, MaxWord (S v) (G v) (A v))
    (turns : ∀ i, L.turn (Link S G A) (directions A c) (T.C.left i) (T.C.right i)) :
    T.Certified A S G c := fun i =>
  L.whole_turn (real := neutral S G) Changes.zero (move_neutral peak) _ _ (turns i)

/-- The lifted variation has the same value even if the value is nonzero.
The last conjunct retains both exterior values and the parity of the
two real children. In particular any odd entry survives the lift. -/
theorem balanced_lift (pos : 0 < k) (gate : T.AtGates)
    (last : T.Last (directions A c)) (cert : T.Certified A S G c)
    {y : Port n m → ℤ} {v : ℝ} (var : Changes (T.dom A S) (T.score A S G) y v)
    (balanced : (T.next pos).Balanced y) :
    ∃ x, Changes S G x v ∧ L.Balanced x ∧ T.Lifted x y := by
  have after := (T.balanced_next pos y).mp balanced
  obtain ⟨x,lift,part⟩ := T.lift_changes A S G gate var
  obtain ⟨w,cent,off,parity⟩ := T.prepare after part
  have total := (T.sum_amounts y).trans after.2.2
  obtain ⟨z,corr,bal,ext,even⟩ := T.C.rectify (directions A c) L.mate_inv last
    (Sum.elim x w) (T.amounts y) (L.Whole (neutral S G))
    (L.whole_add neutral_add) (L.whole_scale neutral_scale)
    ⟨Changes.zero,by simp [Centered]⟩ cert off parity total
  let Z : Port n m → ℤ := fun p => z (.inl p)
  have changeZ : Changes S G (Z - x) 0 := corr.1
  have center : L.Centered (fun p => z (.inr p)) := by
    constructor
    · intro g hg
      have h := corr.2.1 g hg
      simp only [Pi.sub_apply,Sum.elim_inr,Finset.sum_sub_distrib,cent.1 g hg,sub_zero] at h
      exact h
    intro p hp
    simpa only [Pi.sub_apply,Sum.elim_inr,cent.2 p hp,sub_zero] using corr.2.2 p hp
  refine ⟨Z,?_,L.balanced_real z center bal,?_,?_⟩
  · simpa only [sub_add_cancel,zero_add] using changeZ.add lift
  · intro p hp
    exact (ext (.inl p) hp).trans (part.1 p hp)
  intro i p q hl hr
  refine ⟨?_,(part.2 i p q hl hr).2⟩
  have h := even i
  rw [hl,hr,amounts,T.group_real hl,Finset.sum_singleton] at h
  exact h

theorem Lifted.even {x y : Port n m → ℤ} (h : T.Lifted x y) (he : ∀ p, Even (x p))
    (p : Port n m) : Even (y p) := by
  by_cases a : T.away p
  · rw [← h.1 p a]
    exact he p
  unfold away off at a
  push Not at a
  obtain ⟨j,e⟩ := a
  have real : T.visit j = none := by
    cases t : T.visit j with
    | none => rfl
    | some g =>
      obtain ⟨_,u,_,v,_,hl,hr⟩ := T.center j g t
      simp [hl,hr] at e
  obtain ⟨u,v,hl,hr⟩ := T.real j real
  obtain ⟨diff,zero⟩ := h.2 j u v hl hr
  by_cases l : p = u
  · subst p
    have hu := he u
    have hv := he v
    rw [Int.even_iff] at hu hv diff ⊢
    omega
  have r : p = v := Sum.inl.inj ((e (by rw [hl]; exact fun eq => l (Sum.inl.inj eq))).trans hr)
  rw [r,zero]
  exact Even.zero

theorem regular_next (pos : 0 < k) (gate : T.AtGates) (last : T.Last (directions A c))
    (cert : T.Certified A S G c) (reg : L.Regular S G) :
    (T.next pos).Regular (T.dom A S) (T.score A S G) := by
  intro y var balanced
  obtain ⟨x,hx,bx,part⟩ := T.balanced_lift pos gate last cert var balanced
  exact Lifted.even T part (reg x hx bx)

end Round
end TriangleFree.Search.Layout
