-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveHit
public import TriangleFree.FreshTurn
public import TriangleFree.Unwind

@[expose] public section

/-!
Prescribe a bit at the selected visit, then orient all hidden wires.
At an absorbed center with a selected survivor the prescribed bit is
zero and its other cycle bit must also be zero. Every other absorbed
center selects exactly one of its two cycle bits.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r s : Port n m} {j : Fin k}

/-- A simultaneous orientation of the old trace. The two copies of
each surviving mark are read from the real assignment. -/
structure Unwound (T : X.L.Round k) (U V : Assignment n m) (j : Fin k)
    (b : Port n m ⊕ Port n m → Bool) : Prop where
  outside : ∀ z, T.off z → b z = directions U (fun p => U p.1 p.2) z
  connects : ∀ z, ¬ T.off z → b z = b (X.L.mate z)
  start : b (T.C.left j) = directions V (fun _ => false) (T.C.left j)
  parity : ∀ i, xor (xor (X.bits (T.C.left i)) (X.bits (T.C.right i)))
    (xor (b (T.C.left i)) (b (T.C.right i))) = decide (i = j)

namespace Step
variable (step : X.Step T Y r)
include step

theorem orient_hit (U V : Assignment n m) (j : Fin k) :
    ∃ b, Unwound (X := X) T U V j b := by
  let l := fun i => X.bits (T.C.left i)
  let d := fun i => X.bits (T.C.right i)
  have last (i : Fin k) : d i ≠ l (CycleOdd.next i) ↔ i.val + 1 = k := by
    unfold l d
    rw [← T.C.wire]
    exact step.allowed.last i
  have pos := step.pos
  let q : Fin k := ⟨k-1,by omega⟩
  have one : ∃ i, d i ≠ l (CycleOdd.next i) ∧ ∀ u, u ≠ i → d u = l (CycleOdd.next u) := by
    refine ⟨q,(last _).mpr (by simp only [q]; omega),fun u ne => ?_⟩
    exact not_ne_iff.mp fun bad => ne (Fin.ext (by have := (last u).mp bad; simp only [q]; omega))
  obtain ⟨L,R,first,wire,change⟩ := CycleOdd.unwind_words l d one j
    (directions V (fun _ => false) (T.C.left j))
  let b := fun z => if h : ∃ i, T.C.left i = z then L h.choose else
    if e : ∃ i, T.C.right i = z then R e.choose else directions U (fun p => U p.1 p.2) z
  have left (i) : b (T.C.left i) = L i := by
    have e : ∃ u, T.C.left u = T.C.left i := ⟨i,rfl⟩
    simp only [b,dite_eq_left e,T.C.left_inj e.choose_spec]
  have right (i) : b (T.C.right i) = R i := by
    have e : ∃ u, T.C.right u = T.C.right i := ⟨i,rfl⟩
    have off : ¬∃ u, T.C.left u = T.C.right i := fun ⟨u,h⟩ => T.C.separate u i h
    simp only [b,dite_eq_right off,dite_eq_left e,T.C.right_inj e.choose_spec]
  have same (i) : b (T.C.right i) = b (X.L.mate (T.C.right i)) := by
    rw [T.C.wire,right,left,wire]
  refine ⟨b,fun z off => ?_,fun z onTrace => ?_,(left j).trans first,fun i => ?_⟩
  · have a : ¬∃ i, T.C.left i = z := fun ⟨i,h⟩ => (off i).1 h.symm
    have c : ¬∃ i, T.C.right i = z := fun ⟨i,h⟩ => (off i).2 h.symm
    simp only [b,dite_eq_right a,dite_eq_right c]
  · by_cases lft : ∃ i, z = T.C.left i
    · obtain ⟨i,rfl⟩ := lft
      obtain ⟨u,rfl⟩ := CycleOdd.next_surjective k i
      rw [← T.C.wire,X.L.mate_inv]
      exact (same u).symm
    by_cases rgt : ∃ i, z = T.C.right i
    · obtain ⟨i,rfl⟩ := rgt
      exact same i
    exact (onTrace fun i => ⟨fun e => lft ⟨i,e⟩,fun e => rgt ⟨i,e⟩⟩).elim
  · rw [left,right]
    exact change i

variable {U V : Assignment n m} {b : Port n m ⊕ Port n m → Bool}

omit step in
theorem agrees_old_marks (orient : Unwound (X := X) T U V j b)
    (p : Port n m) (hp : X.L.marked p) : b (.inl p) = b (.inr p) := by
  by_cases off : T.away p
  · rw [orient.outside _ off,orient.outside _ ((T.away_clone hp).mp off)]
    rfl
  have eq := orient.connects _ off
  rwa [Layout.mate,ite_eq_left hp] at eq

omit step in
theorem center_off {i : Fin k} {g : Finset (Port n m)} (visit : T.visit i = some g)
    {p q : Port n m} (hl : T.C.left i = .inr p) (hr : T.C.right i = .inr q)
    {a : Port n m} (ha : a ∈ g) (np : a ≠ p) (nq : a ≠ q) : T.off (.inr a) := by
  have hg := (T.center i g visit).1
  intro u
  by_cases eq : u = i
  · subst u
    simp [hl,hr,np,nq]
  cases e : T.visit u with
  | none =>
    obtain ⟨_,_,l,d⟩ := T.real _ e
    simp [l,d]
  | some h =>
    obtain ⟨hh,x,hx,y,hy,l,d⟩ := T.center u _ e
    have ne : h ≠ g := fun t => eq (T.once _ _ _ (by rw [e,t]) visit)
    have sep := Finset.disjoint_left.mp (X.L.apart _ hh _ hg ne)
    rw [l,d]
    exact ⟨fun f => sep hx (Sum.inr.inj f ▸ ha),fun f => sep hy (Sum.inr.inj f ▸ ha)⟩

theorem center_absorbed (orient : Unwound (X := X) T U V j b)
    (part : s ∈ T.groupPart j)
    (single : ∃! p, p ∈ T.fresh ∧ U p.1 p.2 = true)
    (onMark : U s.1 s.2 = true) (g) (hg : g ∈ X.L.groups) (gone : g ∉ T.untouched) :
    ∃! a, a ∈ g ∧ b (.inr a) = true := by
  have visit : ∃ i, T.visit i = some g := by
    by_contra no
    exact gone (T.mem_untouched.mpr ⟨hg,fun i e => no ⟨i,e⟩⟩)
  obtain ⟨i,hi⟩ := visit
  obtain ⟨_,p,hp,q,hq,hl,hr⟩ := T.center i _ hi
  have select : ∀ a ∈ g, a ≠ p → a ≠ q → (b (.inr a) = true ↔ a = s) := by
    intro a ha np nq
    have off := center_off (X := X) hi hl hr ha np nq
    have mem : a ∈ T.groupPart i := by
      rw [T.group_center hi]
      exact Finset.mem_filter.mpr ⟨ha,(T.away_clone ⟨g,hg,ha⟩).mpr off⟩
    rw [orient.outside _ off]
    change U a.1 a.2 = true ↔ _
    exact ⟨fun yes => single.unique ⟨T.mem_fresh.mpr ⟨i,mem⟩,yes⟩
      ⟨T.mem_fresh.mpr ⟨j,part⟩,onMark⟩,fun e => by rw [e]; exact onMark⟩
  have pair := orient.parity i
  rw [hl,hr] at pair
  have opp := step.allowed.across i _ _ hl hr
  by_cases eq : i = j
  · subst j
    have lp := orient.start
    rw [hl] at lp
    change b (.inr p) = false at lp
    rw [decide_eq_true rfl,lp] at pair
    have rq := (by decide : ∀ a d f : Bool, a ≠ d → xor (xor a d) (xor false f) = true →
      f = false) _ _ _ opp pair
    rw [T.group_center hi] at part
    obtain ⟨sg,away⟩ := Finset.mem_filter.mp part
    have off := (T.away_clone ⟨g,hg,sg⟩).mp away
    exact ⟨s,⟨sg,(orient.outside _ off).trans onMark⟩,fun a h =>
      (select a h.1 (fun e => Bool.false_ne_true (lp.symm.trans (e ▸ h.2)))
        (fun e => Bool.false_ne_true (rq.symm.trans (e ▸ h.2)))).mp h.2⟩
  rw [decide_eq_false eq] at pair
  have ne := (by decide : ∀ a d f h : Bool, a ≠ d → xor (xor a d) (xor f h) = false →
    f ≠ h) _ _ _ _ opp pair
  have endpoints (a) (ha : a ∈ g) (yes : b (.inr a) = true) : a = p ∨ a = q := by
    by_contra! h
    have eqs := (select a ha h.1 h.2).mp yes
    have off := center_off (X := X) hi hl hr ha h.1 h.2
    have mem : a ∈ T.groupPart i := by
      rw [T.group_center hi]
      exact Finset.mem_filter.mpr ⟨ha,(T.away_clone ⟨g,hg,ha⟩).mpr off⟩
    exact Finset.disjoint_left.mp (T.group_apart i j eq) mem (eqs.symm ▸ part)
  by_cases yes : b (.inr p) = true
  · exact ⟨p,⟨hp,yes⟩,fun a h => (endpoints a h.1 h.2).resolve_right
      (fun e => ne (yes.trans (e ▸ h.2).symm))⟩
  have yes' : b (.inr q) = true := Bool.eq_true_of_not_eq_false fun h =>
    ne ((Bool.eq_false_iff.mpr yes).trans h.symm)
  exact ⟨q,⟨hq,yes'⟩,fun a h => (endpoints a h.1 h.2).resolve_left (fun e => yes (e ▸ h.2))⟩

theorem center_recovered (orient : Unwound (X := X) T U V j b)
    (part : s ∈ T.groupPart j)
    (single : ∀ g ∈ Y.L.groups, ∃! p, p ∈ g ∧ U p.1 p.2 = true)
    (onMark : U s.1 s.2 = true) (g) (hg : g ∈ X.L.groups) :
    ∃! a, a ∈ g ∧ b (.inr a) = true := by
  by_cases old : g ∈ T.untouched
  case neg =>
    have new : T.fresh ∈ Y.L.groups := by
      rw [step.layout]
      exact (T.mem_next step.pos).mpr (.inl rfl)
    exact step.center_absorbed orient part (single _ new) onMark g hg old
  have next : g ∈ Y.L.groups := by
    rw [step.layout]
    exact (T.mem_next step.pos).mpr (.inr old)
  have same (a) (ha : a ∈ g) : b (.inr a) = U a.1 a.2 :=
    orient.outside _ ((T.away_clone ⟨g,hg,ha⟩).mp (T.untouched_away old ha))
  obtain ⟨p,⟨hp,sel⟩,unique⟩ := single g next
  exact ⟨p,⟨hp,(same p hp).trans sel⟩,fun a h => unique a ⟨h.1,(same a h.1).symm.trans h.2⟩⟩

end Step
end TriangleFree.Search.Position
