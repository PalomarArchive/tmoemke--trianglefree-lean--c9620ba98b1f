-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchOther
public import TriangleFree.CertBatchAlternative
public import TriangleFree.CertBatchKeep
public import TriangleFree.CertDecodeFree
public import TriangleFree.CertRecovery

@[expose] public section

/-!
Preserve the exceptional center of one protected alternate. The
original lift on which each reversal is requested may depend on
that center and on all choices already made for this alternate.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey ones)

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Cut W D K} {g : Finset (Port n m)}
    {U B : Assignment n m} {π : Fin n → Finset (GateKey m)}

structure OtherLift (X Z : Cut W D K) (g : Finset (Port n m))
    (U B : Assignment n m) : Prop where
  top : ∀ v, MaxWord (D v) (Z.paid v) (B v)
  before : Z.B.project B = U
  off : ∀ p ∈ g, X.B.project B p.1 p.2 = false
  single : ∀ j ∈ X.L.groups, j ≠ g → ∃! p, p ∈ j ∧ X.B.project B p.1 p.2 = true
  ordinary : ∀ p : Port n m, X.B.project B p.1 p.2 ≠ X.B.project B (X.L.wire p).1 (X.L.wire p).2 ↔
    U p.1 p.2 ≠ U (Z.L.wire p).1 (Z.L.wire p).2
  fixed : ∀ p : Port n m, U p.1 p.2 ≠ U (Z.L.wire p).1 (Z.L.wire p).2 →
    X.B.project B p.1 p.2 = U p.1 p.2

theorem GateStack.other_before (hist : P.GateStack π Y) (tail : Y.GateStack π Z)
    (live : g ∈ Z.L.groups) (old : g.image Z.B.frame.lab ∈ P.H)
    (rows : ∀ A, Z.B.project A = U → ∀ h ∈ Z.H, h ∉ P.H → ones A h = 1)
    (ex : ∀ v, Z.GateExposure v (π v)) (alt : Y.OtherLift Z g U B) :
    ∃ C, P.OtherLift Z g U C := by
  induction hist generalizing B with
  | start => exact ⟨_,alt⟩
  | @move q A c X _ act ih =>
    have piece : X.GateStack π (X.refresh act) := .move .start act
    exact ih (piece.append tail) (B := B) ⟨alt.top,alt.before,alt.off,alt.single,alt.ordinary,alt.fixed⟩
  | @push j X Y T r prev step keys ih =>
    have piece : X.GateStack π Y := .push .start step keys
    have mem := prev.subset old
    obtain ⟨hg,label⟩ := tail.keep_label live (piece.subset mem)
    have stay := step.untouched_of_old hg (by rw [label]; exact mem)
    have all : ∀ h ∈ Z.H, h ∉ X.H → ones B h = 1 :=
      fun h hh out => rows _ alt.before h hh (fun hp => out (prev.subset hp))
    have rev : ∀ v C, MaxWord (D v) (Z.paid v) C → Y.B.f v C = Y.B.project B v →
        ∀ s ∈ T.sites X.A v, Y.B.project B v s.i = false →
          ∃ C', MaxWord (D v) (Z.paid v) C' ∧ X.B.f v C' = flip (X.B.f v C) s.i s.j := by
      intro v C top eq t ht off
      have st := tail.single B (fun h hh out => all h hh (fun hx =>
        out (by rw [step.row]; exact Finset.mem_insert_of_mem hx))) eq
      exact step.decode_gate (keys v) st (step.single_of_rows tail all eq)
        (ex v) top ht (by rw [eq]; exact off)
    obtain ⟨A,peak,eq,off,single,faults,fixed⟩ := step.lift_alt alt.top rev stay alt.off alt.single
    obtain ⟨_,stack⟩ := tail.stack
    refine ih (piece.append tail) (B := A) ⟨peak,(stack.same_above eq).1.trans alt.before,
      off,single,fun p => (faults p).trans (alt.ordinary p),fun p hp => ?_⟩
    exact (fixed p ((alt.ordinary p).mpr hp)).trans (alt.fixed p hp)

theorem GateStack.other {E : Position W D K} (hist : P.GateStack π E.cut)
    (alt : E.Alternate g U) (funds : E.FundedRows) (old : g.image E.B.frame.lab ∈ P.H)
    {q} (act : Active E.L E.S E.G q E.A E.c)
    (zero : ∀ h ∈ E.H, h ∉ P.H → (E.refresh act).payment.fee h = 0)
    (ex : ∀ v, E.cut.GateExposure v (π v)) :
    ∃ C, P.OtherLift E.cut g U C := by
  obtain ⟨B,h⟩ := alt.other
  exact hist.other_before .start alt.live old
    (fun _ eq a ha out => alt.rows funds act eq a ha (fun e => out (e.symm ▸ old))
      (zero a ha out)) ex (B := B)
      ⟨h.top,h.before,h.off,h.single,h.ordinary,h.fixed⟩

end TriangleFree.Search.Cut
