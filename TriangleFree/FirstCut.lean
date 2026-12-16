-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Link
public import TriangleFree.RestoreBackwards
public import TriangleFree.ParitySystem

@[expose] public section

/-!
The first contraction has no absorbed centers. We keep the original
product coordinates, setting both ends of each hidden wire to zero
on the exterior. Only equality of product scores enters the cut.
The value of each integer variation uses the actual real score.
-/

namespace TriangleFree.Search.FirstCut
open TriangleFree.Dual TriangleFree.Restore TriangleFree.ParitySystem
open scoped Classical

noncomputable section

variable {n m k : ℕ} {W : Wires n m}
    (C : CycleOdd.Trace W.rev k) (S : Domain n m) (G : Table n m ℝ) (A : Assignment n m)

def used (p : Port n m) : Prop :=
  (∃ i, C.left i = p) ∨ ∃ i, C.right i = p

def exterior (X : Word (n*m)) : Word (n*m) := fun e =>
  if used C (finProdFinEquiv.symm e) then false else X e

def relative (X : Word (n*m)) (p : Port n m) : Bool :=
  xor (X (finProdFinEquiv p)) (A p.1 p.2)

/-- The number of words with strictly smaller score is an exact
rational label for each of the finitely many attained scores. -/
def label (x : ℝ) : ℚ :=
  (Finset.univ.filter (fun X => weight G X < x)).card

theorem label_lt {X : Word (n*m)} {y : ℝ} (lt : weight G X < y) :
    label G (weight G X) < label G y := by
  apply Nat.cast_lt.mpr
  apply Finset.card_lt_card
  constructor
  · intro Z h
    obtain ⟨hu,hz⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hu,hz.trans lt⟩
  · intro rev
    have mem := rev (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp mem).2

theorem label_eq {X Y : Word (n*m)} :
    label G (weight G X) = label G (weight G Y) ↔ weight G X = weight G Y := by
  refine ⟨fun h => ?_,congrArg (label G)⟩
  exact le_antisymm (le_of_not_gt fun g => (label_lt G g).ne h.symm)
    (le_of_not_gt fun g => (label_lt G g).ne h)

def cut : Restore.Cut (n*m) k where
  words := product S
  score X := label G (weight G X)
  exterior := exterior C
  left X i := relative A X (C.left i)
  right X i := relative A X (C.right i)

def step : Restore.Contraction (n*m) k ℝ where
  cut := cut C S G A
  price := weight G
  equal _ _ h := (label_eq G).mp h.2.2.2
  absorbed := ∅
  survivors _ := ∅
  first _ := false
  dummy := by simp
  closed U := ∀ p : Port n m, U (finProdFinEquiv p) = U (finProdFinEquiv (W.rev p))
  origin := fun _ => rfl

theorem linked_flip {p q : Port n m} (peak : ∀ v, MaxWord (S v) (G v) (A v))
    (link : Link S G A p q) :
    flip (pack A) (finProdFinEquiv p) (finProdFinEquiv q) ∈ product S ∧
      weight G (flip (pack A) (finProdFinEquiv p) (finProdFinEquiv q)) = weight G (pack A) := by
  obtain ⟨v,i⟩ := p
  obtain ⟨w,j⟩ := q
  obtain ⟨eq,turn⟩ := link
  change v = w at eq
  subst w
  change Turn (S v) (G v) (A v) i j at turn
  have mem : pack A ∈ product S := (mem_product S _).mpr (by
    rw [read_pack]
    exact fun u => (peak u).1)
  constructor
  · apply flip_mem mem
    rw [read_pack]
    exact turn.2.1
  · apply Finset.sum_congr rfl
    intro u _
    by_cases h : u = v
    · subst u
      rw [flip_at, read_pack]
      exact le_antisymm ((peak v).2 _ turn.2.1) (turn.2.2 _ (peak v).1)
    rw [flip_elsewhere _ h]

def toggle (i : Fin k) : Word (n*m) :=
  flip (pack A) (finProdFinEquiv (C.left i)) (finProdFinEquiv (C.right i))

theorem exterior_toggle (i : Fin k) : exterior C (toggle C A i) = exterior C (pack A) := by
  funext e
  obtain ⟨p,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective e
  by_cases onCycle : used C p
  · simp [exterior,onCycle]
  have hl : p ≠ C.left i := fun e => onCycle (.inl ⟨i,e.symm⟩)
  have hr : p ≠ C.right i := fun e => onCycle (.inr ⟨i,e.symm⟩)
  simp [exterior,toggle,flip,hl,hr]

@[simp] theorem relative_pack (p : Port n m) : relative A (pack A) p = false := by
  simp [relative,pack]

theorem relative_toggle (i : Fin k) (p : Port n m) :
    relative A (toggle C A i) p = decide (p = C.left i ∨ p = C.right i) := by
  by_cases h : p = C.left i ∨ p = C.right i
  · simp only [relative,toggle,flip,Equiv.apply_eq_iff_eq,h,ite_true,pack,
      Equiv.symm_apply_apply,decide_true]
    cases A p.1 p.2 <;> rfl
  simp [relative,toggle,flip,pack,h]

/-- Every visit has its own zero-price correction, including when
several visits of this trace are at the same gate. -/
theorem certified (peak : ∀ v, MaxWord (S v) (G v) (A v))
    (links : ∀ i, Link S G A (C.left i) (C.right i)) :
    (step C S G A).cut.Certified := by
  intro i
  obtain ⟨mem,eq⟩ := linked_flip S G A peak (links i)
  refine ⟨toggle C A i,pack A,⟨mem,?_,exterior_toggle C A i,congrArg (label G) eq⟩,?_,?_⟩
  · apply (mem_product S _).mpr
    rw [read_pack]
    exact fun v => (peak v).1
  · funext j
    simp [step,cut,delta,relative_toggle,C.left_inj.eq_iff,C.separate,unitAt]
  · funext j
    simp [step,cut,delta,relative_toggle,C.right_inj.eq_iff,(C.separate i j).symm,unitAt]

end
end TriangleFree.Search.FirstCut
