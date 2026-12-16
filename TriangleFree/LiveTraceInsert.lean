-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveTracePath
public import TriangleFree.ExposeLayer

@[expose] public section

/-!
Installing the initial reference orientations for a new price trace.
A path can start at a new site, enter it through either child, or
survive without another site, including inheritance after absorption.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m h k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (Y : Position W D K) (p : Port n m)
    (out : Word m → Fin (h+1) → ZMod 2)

def output (Z : Word m) : ZMod 2 := if Y.B.f p.1 Z p.2 then 1 else 0

def over (Z : Word m) (l : Fin (h+2)) : ZMod 2 :=
  if a : l.val < h+1 then out Z ⟨l.val,a⟩ else Y.output p Z

theorem over_last (Z : Word m) :
    Y.over p out Z (Fin.last (h+1)) = Y.output p Z := by simp [over]

theorem over_old (l : Fin (h+1)) (Z : Word m) :
    Y.over p out Z l.castSucc = out Z l := by simp [over,l.isLt]

theorem over_branch (ori : Word m → Bool) (l : Fin (h+1)) (Z : Word m) :
    branchBit (Y.over p out) ori l.castSucc Z = branchBit out ori l Z := by
  simp only [branchBit,Fin.val_castSucc]
  split
  · simp [over,show l.val - 1 < h+1 by omega]
  rfl

theorem over_top (ori : Word m → Bool) (Z : Word m) :
    branchBit (Y.over p out) ori (Fin.last (h+1)) Z = decide (out Z (Fin.last h) ≠ 0) := by
  simp [branchBit,over,Fin.last]

variable {Y p out} {X : Position W D K} {T : X.L.Round k} {r : Port n m}
    {v : Fin n} {s : ParitySite m} {i : Fin m} {ori : Word m → Bool}

namespace Step
variable (step : X.Step T Y r)
include step

theorem child_lift (hs : s ∈ T.sites X.A v) (child : i = s.i ∨ i = s.j) (b : Bool) :
    ∃ U, MaxWord (D v) (X.paid v) U ∧ X.B.f v U i = b ∧ Y.B.f v U = Y.A v := by
  have turn := step.base_turn hs
  rw [step.layer_start] at turn
  have choose : ∃ Z, MaxWord (X.S v) (X.current v) Z ∧ Z i = b ∧
      T.proj X.A v Z = T.proj X.A v (X.A v) := by
    by_cases h : X.A v i = b
    · exact ⟨_,X.now.peak v,h,rfl⟩
    exact ⟨_,turn.2,by simp [flip,child]; cases b <;> simp_all,
      ParitySites.flip_at (T.sites_pairwise X.A v) hs _⟩
  obtain ⟨Z,hZ,eq,same⟩ := choose
  rw [X.B.dom] at hZ
  obtain ⟨U,hu,hu',_⟩ := (X.payment.fiber v).lift hZ
  refine ⟨U,hu,by rw [hu',eq],?_⟩
  rw [step.sites,step.assignment]
  change T.proj X.A v (X.B.f v U) = _
  rw [hu']
  exact same

theorem path_birth (hs : s ∈ T.sites X.A v) (child : i = s.i ∨ i = s.j) :
    Y.PathStart (v,s.i) (fun U (_ : Fin 1) => Y.output (v,s.i) U)
      (fun U => X.B.f v U i) := by
  intro l b
  obtain ⟨U,hu,eq,same⟩ := step.child_lift hs child b
  refine ⟨U,by rw [step.same_score]; exact hu,fun _ _ => ?_,?_,fun _ => same⟩
  · change (if Y.B.f v U s.i then (1 : ZMod 2) else 0) = 0
    rw [same,step.assignment]
    change (if T.proj X.A v (X.A v) s.i then (1 : ZMod 2) else 0) = 0
    rw [step.base_off hs]
    rfl
  have e : l = 0 := Fin.ext (by omega)
  simp [e,branchBit,eq]

theorem path_survives (old : X.PathModel p out ori) (refs : X.PathRefs p out ori)
    (pos : X.Positive) (away : T.away p) : Y.PathStart p out ori := by
  by_cases zero : Y.p p = 0
  · have fresh : p ∈ T.fresh := by
      by_contra no
      exact (pos p old.mark).ne' ((step.prices.keep p away no).symm.trans zero)
    obtain ⟨U,best,eq,_⟩ := X.lift
    have off : X.B.f p.1 (U p.1) p.2 = false := by
      have z := step.zero p fresh
      rw [step.assignment] at z
      rw [eq,← T.project_outside X.A X.A p away]
      exact z
    have hz : out (U p.1) (Fin.last h) = 0 := by
      rw [old.top _ (best p.1).1,off]
      rfl
    intro l b
    obtain ⟨V,hV,e,h0,hb⟩ := path_references_at (old.flex refs (pos p old.mark))
      (best p.1) hz l b
    refine ⟨V,by rw [step.same_score]; exact hV,h0,hb,fun _ => ?_⟩
    rw [step.sites,step.assignment]
    change T.proj X.A p.1 (X.B.f p.1 V) = _
    rw [e,eq]
    rfl
  intro l b
  obtain ⟨V,hV,h0,hb⟩ := refs l b
  exact ⟨V,by rw [step.same_score]; exact hV,h0,hb,fun he => (zero he).elim⟩

theorem path_extends (old : X.PathModel (v,i) out ori) (refs : X.PathRefs (v,i) out ori)
    (pos : X.Positive) (hs : s ∈ T.sites X.A v) (child : i = s.i ∨ i = s.j) :
    Y.PathStart (v,s.i) (Y.over (v,s.i) out) ori := by
  have off (Z : Word m) (eq : Y.B.f v Z = Y.A v) : Y.output (v,s.i) Z = 0 := by
    change (if Y.B.f v Z s.i then (1 : ZMod 2) else 0) = 0
    rw [eq,step.assignment]
    change (if T.proj X.A v (X.A v) s.i then (1 : ZMod 2) else 0) = 0
    rw [step.base_off hs]
    rfl
  intro l b
  by_cases top : l = Fin.last (h+1)
  · subst l
    obtain ⟨U,hu,eq,same⟩ := step.child_lift hs child b
    refine ⟨U,by rw [step.same_score]; exact hu,?_,?_,fun _ => same⟩
    · intro a ha
      rw [le_antisymm (Fin.le_last a) ha,Y.over_last,off U same]
    rw [Y.over_top,old.top U hu.1]
    change decide ((if X.B.f v U i then (1 : ZMod 2) else 0) ≠ 0) = b
    rw [eq]
    cases b <;> decide
  obtain ⟨U,hu,eq,same⟩ := step.child_lift hs child false
  have hz : out U (Fin.last h) = 0 := by
    rw [old.top U hu.1]
    change (if X.B.f v U i then (1 : ZMod 2) else 0) = 0
    rw [eq]
    rfl
  have prev : ∃ a : Fin (h+1), l = a.castSucc := by
    have ne : l.val ≠ h+1 := fun e => top (Fin.ext e)
    exact ⟨⟨l.val,by omega⟩,rfl⟩
  obtain ⟨a,rfl⟩ := prev
  obtain ⟨V,hV,e,h0,hb⟩ := path_references_at (old.flex refs (pos _ old.mark)) hu hz a b
  have live : Y.B.f v V = Y.A v := by
    rw [step.sites] at same ⊢
    change T.proj X.A v (X.B.f v V) = _
    change X.B.f v V = X.B.f v U at e
    rw [e]
    exact same
  refine ⟨V,by rw [step.same_score]; exact hV,?_,by rw [Y.over_branch,hb],fun _ => live⟩
  intro j hj
  by_cases last : j = Fin.last (h+1)
  · rw [last,Y.over_last,off V live]
  have ne : j.val ≠ h+1 := fun e => last (Fin.ext e)
  rw [over,dite_eq_left (show j.val < h+1 by omega)]
  exact h0 _ hj

end Step
end TriangleFree.Search.Position
