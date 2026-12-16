-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveAlternate
public import TriangleFree.FreshReturn

@[expose] public section

/-!
A witness for an untouched center must select at least one mark at
the new center. Only agreement on the cycle wires is needed. Otherwise
the signed turns on the cycle would balance with odd coefficients.
-/
namespace TriangleFree.Search.Position.Step
open TriangleFree.Dual TriangleFree.CycleOdd
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
  {X Y : Position W D K} {T : X.L.Round k} {r : Port n m}
  {g : Finset (Port n m)} {U : Assignment n m}
  (step : X.Step T Y r)
include step

theorem some_fresh (alt : X.Alternate g U) (stay : g ∈ T.untouched)
    (agree : ∀ p : Port n m, ¬T.away p → U p.1 p.2 = U (X.L.wire p).1 (X.L.wire p).2) :
    ∃ p ∈ T.fresh, T.project X.A U p.1 p.2 = true := by
  by_contra none
  let b := directions U (fun p => U p.1 p.2)
  have matched (i : Fin k) : b (T.C.right i) = b (X.L.mate (T.C.right i)) := by
    cases t : T.C.right i with
    | inl p =>
      by_cases marked : X.L.marked p
      · rw [Layout.mate,ite_eq_left marked]
        rfl
      rw [Layout.mate,ite_eq_right marked]
      exact agree p (fun h => (h i).2 t.symm)
    | inr p =>
      by_cases marked : X.L.marked p <;> simp [Layout.mate,marked,b,directions]
  let d := fun a => xor (b a) (X.bits a)
  have same (i : Fin k) : d (T.C.left i) = d (T.C.right i) := by
    cases t : T.visit i with
    | none =>
      obtain ⟨p,q,hl,hr⟩ := T.real i t
      have off := Bool.eq_false_iff.mpr (fun h => none ⟨p,T.fresh_of_left hl,h⟩)
      rw [(T.project_pair X.A step.allowed.gate U i hl hr).1] at off
      rw [hl,hr]
      exact (by decide : ∀ a b u v : Bool, xor (xor a b) (xor u v) = false →
        xor u a = xor v b) _ _ _ _ off
    | some f =>
      obtain ⟨hf,p,hp,q,hq,hl,hr⟩ := T.center i f t
      have ne : f ≠ g := fun eq => (T.mem_untouched.mp stay).2 i (by rwa [← eq])
      obtain ⟨s,⟨hs,on⟩,uniq⟩ := alt.single f hf ne
      have distinct : p ≠ q := fun e => T.C.separate i i (by rw [hl,hr,e])
      have hit : s = p ∨ s = q := by
        by_contra outside
        have away := (T.inherited_iff t hl hr hs).mpr (not_or.mp outside)
        have fresh : s ∈ T.fresh := T.mem_fresh.mpr
          ⟨i,by rw [T.group_center t]; exact Finset.mem_filter.mpr ⟨hs,away⟩⟩
        exact none ⟨s,fresh,(T.project_outside X.A U s away).trans on⟩
      have opposite : U p.1 p.2 ≠ U q.1 q.2 := by
        intro eq
        rcases hit with rfl | rfl
        · exact distinct (uniq q ⟨hq,eq.symm.trans on⟩).symm
        exact distinct (uniq p ⟨hp,eq.trans on⟩)
      rw [hl,hr]
      exact (by decide : ∀ a b u v : Bool, a ≠ b → u ≠ v → xor u a = xor v b)
        _ _ _ _ (step.allowed.across i p q hl hr) opposite
  let z := fun i => sgn (d (T.C.left i))
  let s := fun a => sgn (X.bits a)
  have signs (a) : sgn (d a) * s a = sgn (b a) :=
    (by decide : ∀ u v : Bool, sgn (xor u v) * sgn v = sgn u) _ _
  have balanced (i) : z i * s (T.C.right i) = z (next i) * s (T.C.left (next i)) := by
    unfold z
    rw [same,signs,signs,matched,T.C.wire]
  let j : Fin k := ⟨0,step.pos⟩
  apply X.generic _ (T.C.generated step.allowed.turns s z) (T.C.balanced X.L.mate_inv balanced)
    (T.C.left j)
  rw [T.C.at_left]
  exact (signs (T.C.left j)).symm ▸ odd_sgn _

end TriangleFree.Search.Position.Step
