-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBatchPop
public import TriangleFree.CertDecodeFree

@[expose] public section

/-!
Repeated expiry at arbitrary gates. The decoding theorem is applied
before the last segment, and only on layers whose original rows vanish
at the endpoint. The nonsingleton rows in the retained prefix do not
enter the decoding argument.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey ones)
open scoped Classical

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y P : Cut W D K} {Z V : Position W D K} {π : Fin n → Finset (GateKey m)}

theorem GateStack.batch_before (hist : P.GateStack π Y) (tail : Y.GateStack π Z.cut)
    (keep : Z.Retain V) (zero : ∀ h ∈ Z.H, h ∉ P.H → V.payment.fee h = 0)
    (rows : ∀ U, Z.B.project U = Z.A → ∀ h ∈ Z.H, h ∉ P.H → ones U h = 1)
    (ex : ∀ v, Z.cut.GateExposure v (π v)) (s : Y.BatchState Z V) :
    Nonempty (P.BatchState Z V) := by
  induction hist with
  | start => exact ⟨s⟩
  | @move q A c X _ act ih =>
    obtain ⟨back⟩ := BatchState.forget act s
    have piece : X.GateStack π (X.refresh act) := .move .start act
    exact ih (piece.append tail) back
  | @push j X Y T r prev step keys ih =>
    have all : ∀ h ∈ Z.H, h ∉ X.H → ones s.lift h = 1 :=
      fun h hh out => rows _ s.before h hh (fun hp => out (prev.subset hp))
    have vanish := zero (T.newRow X.B X.A X.c) (tail.subset (by rw [step.row]; simp))
      (fun hp => step.new (prev.subset hp))
    have piece : X.GateStack π Y := .push .start step keys
    suffices Nonempty (X.BatchState Z V) from
      this.elim (fun back => ih (piece.append tail) back)
    apply s.pop step tail keep vanish
    intro v C top eq t ht off
    have st := tail.single s.lift (fun h hh out => all h hh (fun hx =>
      out (by rw [step.row]; exact Finset.mem_insert_of_mem hx))) eq
    have one := step.single_of_rows tail all eq
    exact step.decode_gate (keys v) st one (ex v) top ht (by rw [eq]; exact off)

theorem GateStack.batch {d l} (hist : P.GateStack π Z.cut)
    (seg : Z.LiveSegment d l) (funds : Z.FundedRows)
    (agree : (Z.refresh (seg.keep l seg.positive.le le_rfl)).ZeroAgreement)
    (zero : ∀ h ∈ Z.H, h ∉ P.H →
      (Z.refresh (seg.keep l seg.positive.le le_rfl)).payment.fee h = 0)
    (ex : ∀ v, Z.cut.GateExposure v (π v)) :
    Nonempty (P.BatchState Z (Z.refresh (seg.keep l seg.positive.le le_rfl))) := by
  obtain ⟨s⟩ := BatchState.initial _ agree
  exact hist.batch_before .start seg.retain zero
    (fun _ eq a ha out => funds.row_one _ agree eq _ ha (zero a ha out)) ex s

end TriangleFree.Search.Cut
