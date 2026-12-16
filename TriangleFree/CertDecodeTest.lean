-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertDecodeBase

@[expose] public section

/-!
Variation of live slots is structural. Flipping the first child of a
parity test flips its output even when that child is itself a parity
test. No feasible or maximizing gate word is needed for this claim.
-/
namespace TriangleFree
open TriangleFree.Dual

variable {n m k i : ℕ}

theorem ParitySite.toggle (s : ParitySite m) {a : Fin m} (avoid : a ≠ s.j) (U : Word m) :
    s.project (flip U a a) = flip (s.project U) a a := by
  funext b
  by_cases left : b = s.i
  · subst b
    rw [s.mark]
    by_cases hit : s.i = a
    · subst a
      simp only [flip,↓reduceIte,s.mark,or_self,s.distinct.symm]
      cases U s.i <;> cases U s.j <;> cases s.reference <;> rfl
    simp [flip,hit,avoid.symm,s.mark]
  by_cases right : b = s.j
  · subst b
    simp [flip,avoid.symm,s.erased]
  rw [s.outside _ left right]
  simp [flip,s.outside U left right]

theorem ParitySites.toggle {J : List (ParitySite m)} {a : Fin m}
    (avoid : ∀ s ∈ J, a ≠ s.j) (U : Word m) :
    project J (flip U a a) = flip (project J U) a a := by
  induction J generalizing U with
  | nil => rfl
  | cons s J ih =>
    rw [project,Function.comp_apply,Function.comp_apply,s.toggle (avoid _ List.mem_cons_self)]
    exact ih (fun t ht => avoid t (List.mem_cons_of_mem _ ht)) _

namespace Search.Cut
open TriangleFree.Search.Position (GateKey)
variable {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P : Cut W D K} {π : Fin n → Finset (GateKey m)}

/-- Any live bit can be toggled while leaving the others unchanged. -/
theorem Stack.toggle (path : P.Stack X i) (bare : P.Bare)
    {v : Fin n} {a : Fin m} (live : X.L.live (v,a)) (B : Word m) :
    ∃ C, X.B.f v C = flip (X.B.f v B) a a := by
  induction path with
  | start =>
    have eq (U : Word m) : P.B.f v U = U := congrFun (bare.identity (fun _ => U)) v
    exact ⟨flip B a a,by rw [eq,eq]⟩
  | move _ _ ih => exact ih live
  | @push _ _ U V T r _ step ih =>
    rw [step.layout,T.live_next] at live
    obtain ⟨C,h⟩ := ih live.1
    refine ⟨C,?_⟩
    rw [step.sites]
    simp only [Layout.Round.mapped,Function.comp_apply,Layout.Round.proj,h]
    refine ParitySites.toggle ?_ _
    intro s hs eq
    obtain ⟨j,_,right,_⟩ := T.mem_sites U.A hs
    exact live.2 j (by rw [right,eq])

theorem Stack.test (path : P.Stack X i) (bare : P.Bare) (T : X.L.Round k)
    (v : Fin n) (s : ParitySite m) (hs : s ∈ T.sites X.A v) :
    ∃ B C, X.B.f v C = flip (X.B.f v B) s.i s.j := by
  obtain ⟨_,l,r,_⟩ := T.mem_sites X.A hs
  let B : Word m := fun _ => false
  obtain ⟨R,first⟩ := path.toggle bare (T.live_left l) B
  obtain ⟨C,second⟩ := path.toggle bare (T.live_right r) R
  refine ⟨B,C,?_⟩
  rw [second,first]
  funext d
  by_cases hit : d = s.i
  · subst d
    simp [flip,s.distinct]
  simp [flip,hit]

theorem GateStack.test (path : P.GateStack π X) (bare : P.Bare) (T : X.L.Round k)
    (v : Fin n) (s : ParitySite m) (hs : s ∈ T.sites X.A v) :
    ∃ B C, X.B.f v C = flip (X.B.f v B) s.i s.j := by
  obtain ⟨_,st⟩ := path.stack
  exact st.test bare T v s hs

end Search.Cut
end TriangleFree
