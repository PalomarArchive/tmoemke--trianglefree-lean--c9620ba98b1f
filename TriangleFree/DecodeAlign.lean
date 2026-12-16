-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DecodeSingle

@[expose] public section

/-!
Prescribe any subset of the visits of one step while retaining all
keys in the new batch. A selected visit is rigid. At a zero visit
which needs a change, the new batch already matches the prescription
or leaves the site available for induction.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P : Position W D K} {v : Fin n} {B C R : Word m}
    {T : X.L.Round k} {r : Port n m} {s : ParitySite m}
    {π : Fin n → Finset (GateKey m)} {L E : Finset (GateKey m)}
    {witness : Finset (GateKey m) → Word m → Prop} {p : GateKey m}

theorem GateSame.refl (L : Finset (GateKey m)) (B : Word m) : GateSame L B B :=
  fun _ _ => ⟨rfl,rfl⟩

theorem GateSame.trans (a : GateSame L B C) (b : GateSame L C R) : GateSame L B R :=
  fun i hi => ⟨(a i hi).1.trans (b i hi).1,(a i hi).2.trans (b i hi).2⟩

theorem GateSame.restrict (h : GateSame E B C) (sub : L ⊆ E) : GateSame L B C :=
  fun i hi => h i (sub hi)

/-- Lift a change at an unexposed site, retaining the entire projected
word at the preceding cut except at this pair of children. -/
def GateFree (Z : Position W D K) (π : Fin n → Finset (GateKey m)) (v : Fin n)
    (witness : Finset (GateKey m) → Word m → Prop) (L : Finset (GateKey m)) : Prop :=
  ∀ (X Y : Position W D K) (k : ℕ) (T : X.L.Round k) (r : Port n m) (B : Word m),
    X.Step T Y r → (∀ s ∈ T.sites X.A v, X.gateKey Y v s ∈ π v) →
    Y.SingleStack π v B Z → X.GateSingle T Y v B → witness L B →
    MaxWord (D v) (Z.paid v) B → ∀ s ∈ T.sites X.A v,
    Y.B.f v B s.i = false → X.gateKey Y v s ∉ L →
    ∃ C, witness L C ∧ MaxWord (D v) (Z.paid v) C ∧ GateSame L B C ∧
      X.B.f v C = flip (X.B.f v B) s.i s.j

namespace GateFree
variable (free : Z.GateFree π v witness E)
    (sub : L ⊆ E) (top : MaxWord (D v) (Z.paid v) B)
    (ready : witness E C) (other : MaxWord (D v) (Z.paid v) C)
    (same : GateSame L B C)
    (only : ∀ j ∈ E, j ∉ L → j.2 B = false → j = p)
include free sub top ready other same only

theorem align_layer (step : X.Step T Y r)
    (keys : ∀ s ∈ T.sites X.A v, X.gateKey Y v s ∈ π v)
    (tail : Y.SingleStack π v B Z) (one : X.GateSingle T Y v B)
    (proj : Y.B.f v C = Y.B.f v B)
    (I : Finset (Fin m)) (away : ∀ t ∈ T.sites X.A v, t.i ∈ I → X.gateKey Y v t ≠ p) :
    ∃ R, witness E R ∧ MaxWord (D v) (Z.paid v) R ∧ GateSame E C R ∧
      Y.B.f v R = Y.B.f v B ∧ ∀ t ∈ T.sites X.A v, t.i ∈ I → X.B.f v B t.i = X.B.f v R t.i := by
  induction I using Finset.induction_on with
  | empty => exact ⟨C,ready,other,.refl _ _,proj,fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i I _ ih =>
    obtain ⟨R,hr,mr,stay,view,old⟩ :=
      ih (fun t ht mem => away t ht (Finset.mem_insert_of_mem mem))
    by_cases ok : ∀ t ∈ T.sites X.A v, t.i = i → X.B.f v B t.i = X.B.f v R t.i
    · refine ⟨R,hr,mr,stay,view,?_⟩
      intro t ht mem
      exact (Finset.mem_insert.mp mem).elim (ok t ht) (old t ht)
    push Not at ok
    obtain ⟨s,hs,rfl,ne⟩ := ok
    have off : Y.B.f v B s.i = false := Bool.eq_false_iff.mpr fun on =>
      ne (step.selected_gate tail one top mr view hs on)
    have outside : X.gateKey Y v s ∉ E := by
      intro he
      by_cases hl : X.gateKey Y v s ∈ L
      · exact ne (((same.trans (stay.restrict sub)) _ hl).1)
      exact away _ hs (Finset.mem_insert_self _ _) (only _ he hl off)
    obtain ⟨Q,hq,mq,fixE,flipEq⟩ := free _ _ _ _ _ R step keys (tail.change view)
      (one.change view) hr mr s hs (by rw [view,off]) outside
    refine ⟨Q,hq,mq,stay.trans fixE,(step.gate_flip hs flipEq).trans view,?_⟩
    intro t ht mem
    rw [flipEq]
    by_cases eq : t.i = s.i
    · rw [eq]
      simp only [flip,true_or,↓reduceIte]
      exact (by decide : ∀ a b : Bool, a ≠ b → a = (!b)) _ _ ne
    rw [flip,ite_eq_right (not_or.mpr ⟨eq,Step.gate_apart hs ht⟩)]
    exact old t ht ((Finset.mem_insert.mp mem).resolve_left eq)

/-- Run the alignment through the whole remaining stack. The protected
key p varies on a fiber of the starting cut, so none of these higher
layers can contain that key. -/
theorem align_stack (path : P.SingleStack π v B X) (tail : X.SingleStack π v B Z)
    (proj : X.B.f v C = X.B.f v B)
    (varies : ∃ U V, P.B.f v U = P.B.f v V ∧ p.1 U ≠ p.1 V) :
    ∃ R, witness E R ∧ MaxWord (D v) (Z.paid v) R ∧ GateSame E C R ∧
      P.B.f v R = P.B.f v B := by
  induction path generalizing C with
  | start => exact ⟨C,ready,other,.refl _ _,proj⟩
  | @move _ _ _ Y _ act ih =>
    have link : Y.SingleStack π v B (Y.refresh act) := .move .start act
    exact ih ready other same (link.append tail) proj
  | @push k Y V T r prev step keys single ih =>
    have away (t : ParitySite m) (_ : t ∈ T.sites Y.A v) (_ : t.i ∈ Finset.univ) :
        Y.gateKey V v t ≠ p := by
      intro eq
      obtain ⟨U,Q,hU,diff⟩ := varies
      rw [← eq] at diff
      exact diff (congrFun (prev.gates.gate_stable hU) t.i)
    obtain ⟨R,hr,mr,stay,view,all⟩ := free.align_layer sub top ready other same only
      step (keys v) tail single proj Finset.univ away
    have old : Y.B.f v R = Y.B.f v B := step.gate_ext
      (view.trans (step.gate_project v B).symm) (fun s hs => (all s hs (Finset.mem_univ _)).symm)
    have link : Y.SingleStack π v B V := .push .start step keys single
    obtain ⟨Q,hq,mq,still,eq⟩ :=
      ih hr mr (same.trans (stay.restrict sub)) (link.append tail) old
    exact ⟨Q,hq,mq,stay.trans still,eq⟩

end GateFree
end TriangleFree.Search.Position
