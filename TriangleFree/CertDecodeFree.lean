-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertDecodeAlign

@[expose] public section

/-!
Expose roots in the order dictated by the auxiliary prices. When
the requested root is removed, first take its opposite orientation,
then restore the higher layers and all its siblings. This yields a
single-pair flip at the requested cut, without a common order of
local price motions or an assumption of one visit per gate.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (GateKey GateSame)
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Cut W D K} {v : Fin n} {B C : Word m}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}
    {π : Fin n → Finset (GateKey m)} {L E : Finset (GateKey m)}
    {witness : Finset (GateKey m) → Word m → Prop}

theorem GateFree.opposite (free : Z.GateFree π v witness E)
    (step : X.Step T Y r) (keys : ∀ s ∈ T.sites X.A v, X.gateKey Y v s ∈ π v)
    (tail : Y.SingleStack π v B Z) (single : X.GateSingle T Y v B)
    (top : MaxWord (D v) (Z.paid v) B) (hs : s ∈ T.sites X.A v)
    (sub : L ⊆ E) (he : X.gateKey Y v s ∈ E)
    (only : ∀ j ∈ E, j ∉ L → j.2 B = false → j = X.gateKey Y v s)
    (ready : witness E C) (other : MaxWord (D v) (Z.paid v) C)
    (proj : Z.B.f v C = Z.B.f v B) (same : GateSame L B C)
    (diff : X.B.f v B s.i ≠ X.B.f v C s.i) :
    ∃ R, MaxWord (D v) (Z.paid v) R ∧ Z.B.f v R = Z.B.f v B ∧
      GateSame L B R ∧ X.B.f v R = flip (X.B.f v B) s.i s.j := by
  obtain ⟨Q,hq,mq,stay,view⟩ :=
    free.align_stack sub top ready other same only tail .start proj (step.gate_varies hs)
  let I := Finset.univ.erase s.i
  have away (t) (ht : t ∈ T.sites X.A v) (mem : t.i ∈ I) : X.gateKey Y v t ≠ X.gateKey Y v s :=
    step.gate_distinct hs ht (Finset.mem_erase.mp mem).1
  obtain ⟨R,_,mr,still,matchY,agree⟩ := free.align_layer sub top hq mq
    (same.trans (stay.restrict sub)) only step keys tail single view I away
  refine ⟨R,mr,tail.gates.gate_stable matchY,same.trans ((stay.trans still).restrict sub),?_⟩
  apply step.gate_ext
  · rw [Layout.Round.proj,ParitySites.flip_at (T.sites_pairwise X.A v) hs]
    exact matchY.trans (step.gate_project v B).symm
  intro t ht
  by_cases eq : t.i = s.i
  · have kept : X.B.f v C s.i = X.B.f v R s.i := ((stay.trans still) _ he).1
    rw [eq,← kept]
    simp only [flip,true_or,↓reduceIte]
    exact (by decide : ∀ a b : Bool, a ≠ b → b = (!a)) _ _ diff
  rw [flip,ite_eq_right (not_or.mpr ⟨eq,Step.gate_apart hs ht⟩)]
  exact (agree t ht (Finset.mem_erase.mpr ⟨eq,Finset.mem_univ _⟩)).symm

theorem GateExposure.freedom (ex : Z.GateExposure v (π v)) :
    ∃ witness, (∀ A, MaxWord (D v) (Z.paid v) A → witness ∅ A) ∧
      ∀ L, Z.GateFree π v witness L := by
  obtain ⟨w,start,closed,expose⟩ := ex
  refine ⟨w,start,?_⟩
  let d := Fintype.card (GateKey m)
  suffices ∀ b : ℕ, ∀ L : Finset (GateKey m), d - L.card ≤ b → Z.GateFree π v w L from
    fun L => this _ L le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro L hb X Y k T r B step keys tail single ready top s hs off out
    obtain ⟨E,sub,he,unique⟩ := expose L B ready top ⟨_,keys _ hs,out⟩
    have more := Finset.card_lt_card sub
    have bound : E.card ≤ d := Finset.card_le_univ _
    have free := ih (d - E.card) (by omega) E le_rfl
    by_cases mem : X.gateKey Y v s ∈ E
    · obtain ⟨only,C,hc,mc,proj,same,diff⟩ := unique _ mem out off
      obtain ⟨R,mr,eq,agree,flipEq⟩ := free.opposite step keys tail single top hs sub.1 mem only
        hc mc proj same diff
      exact ⟨R,closed _ _ _ ready mr eq agree,mr,agree,flipEq⟩
    obtain ⟨C,_,mc,stay,flipEq⟩ := free _ _ _ _ _ _ step keys tail single he top s hs off mem
    have eq := tail.gates.gate_stable (step.gate_flip hs flipEq)
    exact ⟨C,closed _ _ _ ready mc eq (stay.restrict sub.1),mc,stay.restrict sub.1,flipEq⟩

theorem Step.decode_gate (step : X.Step T Y r)
    (keys : ∀ s ∈ T.sites X.A v, X.gateKey Y v s ∈ π v) (tail : Y.SingleStack π v B Z)
    (single : X.GateSingle T Y v B) (ex : Z.GateExposure v (π v))
    (top : MaxWord (D v) (Z.paid v) B) (hs : s ∈ T.sites X.A v)
    (off : Y.B.f v B s.i = false) :
    ∃ C, MaxWord (D v) (Z.paid v) C ∧ X.B.f v C = flip (X.B.f v B) s.i s.j := by
  obtain ⟨w,start,free⟩ := ex.freedom (π := π)
  obtain ⟨C,_,mc,_,ef⟩ :=
    free ∅ _ _ _ _ _ _ step keys tail single (start _ top) top s hs off (Finset.notMem_empty _)
  exact ⟨C,mc,ef⟩

end TriangleFree.Search.Cut
