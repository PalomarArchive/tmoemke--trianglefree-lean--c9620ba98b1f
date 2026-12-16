-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveHitReal

@[expose] public section

/-!
The actual lift at insertion prices. Projecting it forward reproduces
the entire post-hit assignment. It agrees at all old centers and on
every old cycle wire, and exactly preserves the ordinary faults on the
remaining wires.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r s : Port n m} {j : Fin k}
    {U V : Assignment n m} {b : Port n m ⊕ Port n m → Bool}

def realBits (b : Port n m ⊕ Port n m → Bool) : Assignment n m := fun v a => b (.inl (v,a))

variable (step : X.Step T Y r)
include step

theorem unwrap_single (orient : Unwound (X := X) T U V j b)
    (part : s ∈ T.groupPart j) (onMark : U s.1 s.2 = true)
    (single : ∃! p, p ∈ T.fresh ∧ U p.1 p.2 = true)
    (proj : T.project X.A V = U) : T.project X.A (realBits b) = U := by
  funext v a
  by_cases off : T.away (v,a)
  · exact (T.project_outside X.A (realBits b) (v,a) off).trans (orient.outside _ off)
  obtain ⟨i,u,w,hl,hr,pair⟩ := step.meets_trace off
  obtain ⟨left,right⟩ := T.project_pair X.A step.allowed.gate (realBits b) i hl hr
  rcases pair with rfl | rfl
  · have eq := orient.parity i
    rw [hl,hr] at eq
    refine left.trans (eq.trans ?_)
    by_cases chosen : i = j
    · subst j
      rw [T.group_real hl,Finset.mem_singleton] at part
      rw [decide_eq_true rfl]
      subst s
      exact onMark.symm
    rw [decide_eq_false chosen]
    symm
    apply Bool.eq_false_iff.mpr
    intro bit
    have same := single.unique ⟨T.fresh_of_left hl,bit⟩
      ⟨T.mem_fresh.mpr ⟨j,part⟩,onMark⟩
    exact Finset.disjoint_left.mp (T.group_apart i j chosen)
      (by rw [T.group_real hl,Finset.mem_singleton]; exact same.symm) part
  have erased := (T.project_pair X.A step.allowed.gate V i hl hr).2
  rw [proj] at erased
  exact right.trans erased.symm

theorem unwrap_projects (orient : Unwound (X := X) T U V j b)
    (part : s ∈ T.groupPart j) (onMark : U s.1 s.2 = true)
    (single : ∀ g ∈ Y.L.groups, ∃! p, p ∈ g ∧ U p.1 p.2 = true)
    (proj : T.project X.A V = U) : T.project X.A (realBits b) = U := by
  have mem : T.fresh ∈ Y.L.groups := by
    rw [step.layout]
    exact (T.mem_next step.pos).mpr (.inl rfl)
  exact step.unwrap_single orient part onMark (single _ mem) proj

theorem unwrap_faults (orient : Unwound (X := X) T U V j b) (p : Port n m) :
    (realBits b p.1 p.2 ≠ realBits b (X.L.wire p).1 (X.L.wire p).2 ↔
      U p.1 p.2 ≠ U (Y.L.wire p).1 (Y.L.wire p).2) ∧
    (realBits b p.1 p.2 ≠ realBits b (X.L.wire p).1 (X.L.wire p).2 →
      realBits b p.1 p.2 = U p.1 p.2) := by
  by_cases off : T.away p
  · have eq : Y.L.wire p = X.L.wire p := by
      rw [step.layout]
      exact ite_eq_left off
    have same (q) (away : T.away q) : realBits b q.1 q.2 = U q.1 q.2 :=
      orient.outside _ away
    rw [eq,same p off,same _ ((T.away_wire p).mpr off)]
    simp
  have eq : Y.L.wire p = p := by
    rw [step.layout]
    exact ite_eq_right off
  have ok : realBits b p.1 p.2 = realBits b (X.L.wire p).1 (X.L.wire p).2 := by
    by_cases marked : X.L.marked p
    · rw [X.L.marked_fixed marked]
    have same := orient.connects _ off
    rw [Layout.mate,ite_eq_right marked] at same
    exact same
  simp [eq,ok]

theorem hit_lift {c} (post : Active Y.L Y.S Y.G Y.p U c)
    (agreement : ∀ p : Port n m, Y.L.marked p → U p.1 p.2 = c p)
    (fresh : s ∈ T.fresh) (onMark : U s.1 s.2 = true)
    (branch : ∀ i, s ∉ T.groupPart i → ∀ p : Port n m,
      Relation.EqvGen X.turn (T.C.left i) (.inl p) → T.away p → U p.1 p.2 = Y.A p.1 p.2) :
    ∃ A d, Active X.L X.S X.G X.p A d ∧ T.project X.A A = U ∧
      (∀ p : Port n m, X.L.marked p → A p.1 p.2 = d p) ∧
      ∀ p : Port n m, (A p.1 p.2 ≠ A (X.L.wire p).1 (X.L.wire p).2 ↔
        U p.1 p.2 ≠ U (Y.L.wire p).1 (Y.L.wire p).2) ∧
        (A p.1 p.2 ≠ A (X.L.wire p).1 (X.L.wire p).2 → A p.1 p.2 = U p.1 p.2) := by
  have single (g) (hg : g ∈ Y.L.groups) : ∃! p : Port n m, p ∈ g ∧ U p.1 p.2 = true := by
    obtain ⟨p,⟨hp,yes⟩,uniq⟩ := post.single g hg
    exact ⟨p,⟨hp,(agreement p ⟨g,hg,hp⟩).trans yes⟩,fun a h =>
      uniq a ⟨h.1,(agreement a ⟨g,hg,h.1⟩).symm.trans h.2⟩⟩
  have peak (v) : MaxWord ((X.S v).image (T.proj X.A v)) (Y.current v) (U v) := by
    change MaxWord (T.dom X.A X.S v) _ _
    rw [← step.domain]
    exact post.peak v
  choose V lifted maps _ using fun v => (step.fiber_at_insertion v).lift (peak v)
  have proj : T.project X.A V = U := funext maps
  obtain ⟨j,part⟩ := T.mem_fresh.mp fresh
  obtain ⟨b,orient⟩ := step.orient_hit U V j
  exact ⟨realBits b,fun p => b (.inr p),⟨X.now.funds,
    step.real_recovered orient part onMark lifted proj branch,
    step.center_recovered orient part single onMark⟩,
    step.unwrap_projects orient part onMark single proj,
    agrees_old_marks orient,step.unwrap_faults orient⟩

end TriangleFree.Search.Position.Step
