-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertDecodeGate

@[expose] public section

/-!
For a single gate it suffices to have at most one selected real visit
in each remaining step. This hypothesis can be read from the word
itself and makes no demand on the assignment at any other gate.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey ones)

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Cut W D K} {v : Fin n} {B C : Word m} {A : Assignment n m}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}
    {π : Fin n → Finset (GateKey m)}

def GateSingle (X : Cut W D K) (T : X.L.Round k) (Y : Cut W D K)
    (v : Fin n) (B : Word m) : Prop :=
  ∀ s ∈ T.sites X.A v, ∀ t ∈ T.sites X.A v,
    Y.B.f v B s.i = true → Y.B.f v B t.i = true → s.i = t.i

inductive SingleStack (P : Cut W D K) (π : Fin n → Finset (GateKey m))
    (v : Fin n) (B : Word m) : Cut W D K → Prop
  | start : SingleStack P π v B P
  | move {p A c} {X : Cut W D K} (prev : SingleStack P π v B X)
      (act : Light X.L X.S X.G p A c) : SingleStack P π v B (X.refresh act)
  | push {i} {X Y : Cut W D K} {T : X.L.Round i} {r}
      (prev : SingleStack P π v B X) (step : X.Step T Y r)
      (keys : ∀ w, ∀ s ∈ T.sites X.A w, X.gateKey Y w s ∈ π w)
      (single : X.GateSingle T Y v B) : SingleStack P π v B Y

theorem SingleStack.gates (path : P.SingleStack π v B X) : P.GateStack π X := by
  induction path with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push _ step keys _ ih => exact .push ih step keys

theorem SingleStack.append (path : P.SingleStack π v B X) (tail : X.SingleStack π v B Y) :
    P.SingleStack π v B Y := by
  induction tail with
  | start => exact path
  | move _ act ih => exact .move ih act
  | push _ step keys single ih => exact .push ih step keys single

theorem GateSingle.change (one : X.GateSingle T Y v B) (same : Y.B.f v C = Y.B.f v B) :
    X.GateSingle T Y v C := by
  unfold GateSingle
  rw [same]
  exact one

theorem SingleStack.change (path : P.SingleStack π v B X) (same : P.B.f v C = P.B.f v B) :
    P.SingleStack π v C X := by
  induction path with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push old step keys single ih =>
    exact .push ih step keys (single.change ((old.gates.push step keys).gate_stable same))

theorem Step.single_of_rows (step : X.Step T Y r) (tail : Y.GateStack π Z)
    (rows : ∀ h ∈ Z.H, h ∉ X.H → ones A h = 1) (eq : Y.B.f v B = Y.B.project A v) :
    X.GateSingle T Y v B := by
  intro s hs t ht on yes
  obtain ⟨_,l,_⟩ := T.mem_sites X.A hs
  obtain ⟨_,l',_⟩ := T.mem_sites X.A ht
  rw [eq] at on yes
  exact congrArg Prod.snd (step.gate_single tail rows (T.fresh_of_left l)
    (T.fresh_of_left l') on yes)

theorem GateStack.single_before (path : P.GateStack π X) (tail : X.GateStack π Z)
    (A : Assignment n m) (rows : ∀ h ∈ Z.H, h ∉ P.H → ones A h = 1)
    (eq : P.B.f v B = P.B.project A v) : P.SingleStack π v B X := by
  induction path with
  | start => exact .start
  | @move _ _ _ Y _ act ih =>
    have link : Y.GateStack π (Y.refresh act) := .move .start act
    exact .move (ih (link.append tail)) act
  | @push _ Y V R _ prev step keys ih =>
    have link : Y.GateStack π V := .push .start step keys
    refine .push (ih (link.append tail)) step keys (step.single_of_rows tail (A := A) ?_ ?_)
    · exact fun h hh out => rows h hh (fun e => out (prev.subset e))
    exact (prev.push step keys).gate_stable eq

theorem GateStack.single (path : X.GateStack π Z)
    (A : Assignment n m) (rows : ∀ h ∈ Z.H, h ∉ X.H → ones A h = 1)
    (eq : X.B.f v B = X.B.project A v) : X.SingleStack π v B Z :=
  path.single_before .start A rows eq

theorem Step.selected_gate (step : X.Step T Y r) (path : Y.SingleStack π v B Z)
    (one : X.GateSingle T Y v B)
    (top : MaxWord (D v) (Z.paid v) B) (other : MaxWord (D v) (Z.paid v) C)
    (same : Y.B.f v C = Y.B.f v B)
    (hs : s ∈ T.sites X.A v) (on : Y.B.f v B s.i = true) :
    X.B.f v B s.i = X.B.f v C s.i := by
  obtain ⟨U,hu,rfl⟩ := step.attains_gate hs top
  obtain ⟨V,hv,rfl⟩ := step.attains_gate hs other
  obtain ⟨i,st⟩ := path.gates.stack
  obtain ⟨j,l,h,_⟩ := T.mem_sites X.A hs
  refine (step.rigid st hu hv v same.symm l h on ?_).1
  intro t ne e he
  apply Bool.eq_false_iff.mpr
  intro yes
  have used : ¬T.away (v,e) := fun h => (h t).1 he.symm
  obtain ⟨u,ht,rfl | rfl⟩ := step.site_of_used used
  · exact ne (T.C.left_inj (by rw [he,l,one u ht s hs yes on]))
  obtain ⟨a,_,ha,_⟩ := T.mem_sites X.A ht
  exact T.C.separate t a (he.trans ha.symm)

end TriangleFree.Search.Cut
