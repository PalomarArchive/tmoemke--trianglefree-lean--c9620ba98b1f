-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveHitCycle
public import TriangleFree.FreshReturn

@[expose] public section

/-!
The selected real visit uses an attaining lift. On each other visited
real component the bits outside the visit are unchanged, so the two
possible orientations are supplied by the old word and its turn.
Unvisited components use the same lift as the selected visit.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r s : Port n m} {j : Fin k}
    {U V : Assignment n m} {b : Port n m ⊕ Port n m → Bool}

private theorem to_component {v : Fin n} {u w : Fin m}
    (path : TurnComponent (X.S v) (X.current v) (X.A v) u w) :
    Relation.EqvGen X.turn (.inl (v,u)) (.inl (v,w)) := by
  unfold TurnComponent at path
  induction path with
  | rel i j t => exact .rel _ _ (show Link X.S X.current X.A (v,i) (v,j) from ⟨rfl,t⟩)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

variable (step : X.Step T Y r)
include step

theorem meets_trace {v : Fin n} {a : Fin m} (onTrace : ¬T.away (v,a)) :
    ∃ (i : Fin k) (u w : Fin m), T.C.left i = .inl (v,u) ∧
      T.C.right i = .inl (v,w) ∧ (a = u ∨ a = w) := by
  unfold Layout.Round.away Layout.Round.off at onTrace
  push Not at onTrace
  obtain ⟨i,hi⟩ := onTrace
  cases t : T.visit i with
  | none =>
    obtain ⟨⟨x,u⟩,⟨y,w⟩,hl,hr⟩ := T.real i t
    have eq : x = y := step.allowed.gate i _ _ hl hr
    subst y
    have pair : ((v,a) = (x,u) ∨ (v,a) = (x,w)) := by
      by_cases h : Sum.inl (v,a) = T.C.left i
      · exact .inl (Sum.inl.inj (h.trans hl))
      exact .inr (Sum.inl.inj ((hi h).trans hr))
    obtain rfl : v = x := pair.elim (congrArg Prod.fst) (congrArg Prod.fst)
    exact ⟨i,u,w,hl,hr,pair.imp (congrArg Prod.snd) (congrArg Prod.snd)⟩
  | some g =>
    obtain ⟨_,_,_,_,_,hl,hr⟩ := T.center i _ t
    simp [hl,hr] at hi

private theorem outside_pair {v : Fin n} {i : Fin k} {u w a : Fin m}
    (hl : T.C.left i = .inl (v,u)) (hr : T.C.right i = .inl (v,w))
    (path : Relation.EqvGen X.turn (T.C.left i) (.inl (v,a)))
    (off : ¬(a = u ∨ a = w)) : T.away (v,a) := by
  intro t
  constructor
  · intro l
    have eq := step.separate i t (by rw [← l]; exact path)
    subst t
    exact off (.inl (congrArg Prod.snd (Sum.inl.inj (l.trans hl))))
  intro d
  have eq := step.separate i t (.trans _ _ _ (by rw [← d]; exact path)
    (.symm _ _ (.rel _ _ (step.allowed.turns t))))
  subst t
  exact off (.inr (congrArg Prod.snd (Sum.inl.inj (d.trans hr))))

theorem real_recovered (orient : Unwound (X := X) T U V j b)
    (part : s ∈ T.groupPart j) (onMark : U s.1 s.2 = true)
    (lifted : ∀ v, MaxWord (X.S v) (X.current v) (V v)) (proj : T.project X.A V = U)
    (branch : ∀ i, s ∉ T.groupPart i → ∀ p : Port n m,
      Relation.EqvGen X.turn (T.C.left i) (.inl p) → T.away p → U p.1 p.2 = Y.A p.1 p.2)
    (v : Fin n) : MaxWord (X.S v) (X.current v) (fun a => b (.inl (v,a))) := by
  have outside (a : Fin m) (off : T.away (v,a)) : b (.inl (v,a)) = V v a := by
    have eq : b (.inl (v,a)) = U v a := orient.outside _ off
    rw [eq,← proj]
    exact T.project_outside _ _ _ off
  apply (max_components (X.exchange v) (X.now.peak v) _).mpr
  intro t
  let C := turnBlock (X.S v) (X.current v) (X.A v) t
  by_cases visits : ∃ a ∈ C, ¬T.away (v,a)
  case neg => exact ⟨V v,lifted v,fun a ha => outside a (by_contra fun h => visits ⟨a,ha,h⟩)⟩
  obtain ⟨a,ha,onTrace⟩ := visits
  obtain ⟨i,u,w,hl,hr,hit⟩ := step.meets_trace onTrace
  have edge := step.allowed.turns i
  rw [hl,hr] at edge
  have localTurn : Turn (X.S v) (X.current v) (X.A v) u w :=
    (show Link X.S X.current X.A (v,u) (v,w) from edge).2
  have fromA : Relation.EqvGen X.turn (T.C.left i) (.inl (v,a)) := by
    rw [hl]
    rcases hit with rfl | rfl
    · exact .refl _
    exact .rel _ _ edge
  have through (z) (hz : z ∈ C) : Relation.EqvGen X.turn (T.C.left i) (.inl (v,z)) :=
    .trans _ _ _ fromA (.trans _ _ _
      (.symm _ _ (to_component ((mem_turnBlock _ _).mp ha)))
      (to_component ((mem_turnBlock _ _).mp hz)))
  have parity := orient.parity i
  rw [hl,hr] at parity
  change xor (xor (X.A v u) (X.A v w)) (xor (b (.inl (v,u))) (b (.inl (v,w)))) =
    decide (i = j) at parity
  by_cases chosen : i = j
  · subst j
    rw [T.group_real hl,Finset.mem_singleton] at part
    subst s
    have left := orient.start
    rw [hl] at left
    change b (.inl (v,u)) = V v u at left
    have e := (T.project_pair X.A step.allowed.gate V i hl hr).1
    rw [proj] at e
    rw [decide_eq_true rfl,left] at parity
    have right : b (.inl (v,w)) = V v w :=
      (by decide : ∀ a d f x y : Bool, xor (xor a d) (xor f x) = true →
        xor (xor a d) (xor f y) = true → x = y) _ _ _ _ _ parity (e.symm.trans onMark)
    refine ⟨V v,lifted v,fun z hz => ?_⟩
    by_cases inside : z = u ∨ z = w
    · rcases inside with rfl | rfl <;> assumption
    exact outside z (step.outside_pair hl hr (through z hz) inside)
  have miss : s ∉ T.groupPart i := fun mem =>
    Finset.disjoint_left.mp (T.group_apart i j chosen) mem part
  have rest (z) (hz : z ∈ C) (out : ¬(z = u ∨ z = w)) :
      b (.inl (v,z)) = X.A v z := by
    have off := step.outside_pair hl hr (through z hz) out
    have same := branch i miss (v,z) (through z hz) off
    rw [step.assignment,T.project_outside _ _ _ off] at same
    exact (orient.outside _ off).trans same
  rw [decide_eq_false chosen] at parity
  rcases (by decide : ∀ a d f h : Bool, xor (xor a d) (xor f h) = false →
    (f = a ∧ h = d) ∨ (f = (!a) ∧ h = (!d))) _ _ _ _ parity with same | rev
  · refine ⟨X.A v,X.now.peak v,fun z hz => ?_⟩
    by_cases inside : z = u ∨ z = w
    · rcases inside with rfl | rfl
      · exact same.1
      exact same.2
    exact rest z hz inside
  refine ⟨_,localTurn.2,fun z hz => ?_⟩
  by_cases inside : z = u ∨ z = w
  · rw [flip,ite_eq_left inside]
    rcases inside with rfl | rfl
    · exact rev.1
    exact rev.2
  rw [flip,ite_eq_right inside]
  exact rest z hz inside

end TriangleFree.Search.Position.Step
