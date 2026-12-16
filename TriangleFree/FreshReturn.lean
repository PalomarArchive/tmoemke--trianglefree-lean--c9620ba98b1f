-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FreshSupport
public import TriangleFree.LiveRoot
public import TriangleFree.SecondCycle

@[expose] public section

/-!
The density argument excludes a return at insertion, including a
return to a different mark or a survivor of an absorbed center.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
  {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}
  {U : Finset (Port n m ⊕ Port n m)}
  (step : X.Step T Y r)
include step

/-- At each visit the two cycle arguments already exhaust the old
component's capacity in the cycle. -/
theorem separate (i j : Fin k)
    (path : Relation.EqvGen X.turn (T.C.left i) (T.C.left j)) : i = j := by
  have empty : ReturnSet T Y ∅ :=
    ⟨fun _ h => (Finset.notMem_empty _ h).elim,fun _ h => (Finset.notMem_empty _ h).elim,
     fun _ h => (Finset.notMem_empty _ h).elim⟩
  have unit (z) : CycleOdd.sgn (X.bits z) * CycleOdd.sgn (X.bits z) = 1 := by
    cases X.bits z <;> decide
  obtain ⟨_,only⟩ := two_ports_connected X.generic unit X.L.mate_inv prior_closed
    (step.prior_paired empty)
  by_contra diff
  exact T.C.separate j i (only _ (prior_left i) _ (prior_left j) _ (prior_right i)
    path (.rel _ _ (step.allowed.turns i)) (fun e => diff (T.C.left_inj e)) (T.C.separate i i))

/-- Neither the real end of a new site nor the real end of an
inherited mark can occur in a return support. -/
theorem avoids_fresh (h : ReturnSet T Y U) (p : Port n m) (hp : p ∈ T.fresh) :
    Sum.inl p ∉ U := by
  intro mem
  have unit (z) : CycleOdd.sgn (X.bits z) * CycleOdd.sgn (X.bits z) = 1 := by
    cases X.bits z <;> decide
  obtain ⟨_,only⟩ := two_ports_connected X.generic unit X.L.mate_inv prior_closed
    (step.prior_paired h)
  have forced (i : Fin k) (z) (hz : z ∈ prior T U) (ne : T.C.left i ≠ z)
      (path : Relation.EqvGen X.turn (T.C.left i) z) : z = T.C.right i :=
    only _ (prior_left i) _ hz _ (prior_right i) path (.rel _ _ (step.allowed.turns i)) ne
      (T.C.separate i i)
  obtain ⟨i,hi⟩ := T.mem_fresh.mp hp
  cases t : T.visit i with
  | none =>
    obtain ⟨a,b,hl,hr⟩ := T.real i t
    rw [T.group_real hl,Finset.mem_singleton] at hi
    subst a
    obtain ⟨q,hq,e⟩ := h.real_partner mem
    have eq := forced i _ (prior_real hq) (by rw [hl]; exact fun he => e.ne (Sum.inl.inj he))
      (by rw [hl]; exact step.real_inside e)
    exact step.retired i eq.symm e.symm
  | some g =>
    rw [T.group_center t] at hi
    obtain ⟨gp,off⟩ := Finset.mem_filter.mp hi
    obtain ⟨hg,a,ha,_,_,hl,_⟩ := T.center i g t
    have hm : X.L.marked p := ⟨g,hg,gp⟩
    have out := (T.away_clone hm).mp off i
    exact out.2 (forced i _ (prior_center hm mem) out.1.symm
      (by rw [hl]; exact center_path hg ha gp))

/-- The selected endpoint may be a fresh site or an inherited mark. -/
theorem no_collision (bad : Y.bits (.inl r) ≠ Y.bits (Y.L.mate (.inl r))) :
    ¬ (Y.net (.inl r) bad).Collision := by
  intro collision
  obtain ⟨a,t,l,_,ends,root,leg⟩ := collision.return_walk
  have eq : Y.L.mate (.inl r) = .inr r := by
    rw [Layout.mate,ite_eq_left (step.fresh_mark step.root)]
  change a = .inl r ∨ a = Y.L.mate (.inl r) at root
  change t = a ∨ t = Y.L.mate a at ends
  have last : t = .inl r ∨ t = .inr r := by
    rcases ends with rfl | rfl
    · rwa [eq] at root
    rcases root with rfl | rfl
    · exact .inr eq
    exact .inl (Y.L.mate_inv _)
  rw [eq] at root
  obtain ⟨V,ha,_,partner,inside⟩ := leg.support Y.L.mate_inv (Y.net (.inl r) bad).paired
    (Y.L.turn_symm Y.bits (fun _ _ => Link.symm)) (Y.L.turn_ne Y.bits (fun _ _ => Link.ne))
  have stay (z) (hz : z ∈ V) (left : z ≠ .inl r) (right : z ≠ .inr r) :
      Y.L.mate z ∈ V := by
    have diff (x) (hx : x = Sum.inl r ∨ x = Sum.inr r) : z ≠ x :=
      fun h => hx.elim (fun e => left (h.trans e)) (fun e => right (h.trans e))
    exact (inside z hz (diff a root) (diff t last)).2
  have support : ReturnSet T Y V := by
    refine ⟨fun z hz => ?_,fun p hp out => stay _ hp ?_ (by simp),
      fun p hp out => stay _ hp (by simp) ?_⟩
    · obtain ⟨q,hq,_,e⟩ := partner z hz
      exact ⟨q,hq,e⟩
    · exact fun e => out ((Sum.inl.inj e).symm ▸ step.root)
    · exact fun e => out ((Sum.inr.inj e).symm ▸ step.root)
  rcases root with rfl | rfl
  · exact step.avoids_fresh support r step.root ha
  obtain ⟨z,hz,ne,e⟩ := partner _ ha
  change Y.turn _ _ at e
  cases z with
  | inl _ => exact False.elim e
  | inr p =>
    obtain ⟨g,hg,hr,hp,_⟩ := e
    have he : g = T.fresh := by
      rw [step.layout] at hg
      exact ((T.mem_next step.pos).mp hg).resolve_right (fun old =>
        Finset.disjoint_left.mp (T.fresh_apart old) step.root hr)
    subst g
    have real := stay _ hz (by simp) ne.symm
    rw [Layout.mate,ite_eq_left (step.fresh_mark hp)] at real
    exact step.avoids_fresh support p hp real

end TriangleFree.Search.Position.Step
