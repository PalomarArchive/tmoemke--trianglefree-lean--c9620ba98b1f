-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnsRates
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
The rule for dormant centers. We work on the set of real ports.
Only marks of dormant centers have an owner in this rule. Initially
their rates vanish. A center can start decreasing when all partners of
its selected mark have rate -1. No choice among eligible centers is
prescribed.
-/

namespace TriangleFree.Search

/-- Input to the dormant-center rule. The relation is the symmetric
real turn relation. A selected mark has a partner by exchange with a
zero witness. -/
structure Dormant (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] (P C : Type*) where
  turn : P → P → Prop
  symm : ∀ p q, turn p q → turn q p
  base : P → 𝕂
  values : ∀ p, base p = -1 ∨ base p = 0 ∨ base p = 1
  nonpos : ∀ p q, turn p q → base p + base q ≤ 0
  owner : P → Option C
  selected : C → P
  owns : ∀ c, owner (selected c) = some c
  fresh : ∀ p c, owner p = some c → base p = 0
  live : ∀ c, ∃ q, turn (selected c) q

namespace Dormant
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {P C : Type*} [DecidableEq P] [DecidableEq C]
  (M : Dormant 𝕂 P C) {D E : Finset C} {p q : P} {c : C}

/-- D records the centers which have started decreasing. -/
def rates (D : Finset C) (p : P) : 𝕂 :=
  match M.owner p with
  | none => M.base p
  | some c => if c ∈ D then (if p = M.selected c then 1 else -1) else 0

def Ready (D : Finset C) (c : C) : Prop :=
  ∀ q, M.turn (M.selected c) q → M.rates D q = -1

inductive Run (M : Dormant 𝕂 P C) : Finset C → Prop
  | start : Run M ∅
  | step {D : Finset C} {c : C} : Run M D → c ∉ D → M.Ready D c → Run M (insert c D)

def Finished (D : Finset C) : Prop := M.Run D ∧ ∀ c, M.Ready D c → c ∈ D

theorem selected_rate (D : Finset C) (c : C) :
    M.rates D (M.selected c) = if c ∈ D then 1 else 0 := by
  simp [rates, M.owns]

/-- Every new rate on a dormant center comes from the same charge derivative. -/
theorem center_rate (D : Finset C) (ho : M.owner p = some c) :
    M.rates D p =
      (if p = M.selected c then (-1 : 𝕂) else 1) * (if c ∈ D then -1 else 0) := by
  by_cases hc : c ∈ D <;> by_cases he : p = M.selected c <;> simp [rates, ho, hc, he, M.owns]

theorem unchanged (D : Finset C) (h : M.base p ≠ 0) :
    M.rates D p = M.base p := by
  cases ho : M.owner p with
  | none => simp [rates, ho]
  | some c => exact (h (M.fresh p c ho)).elim

theorem rates_values (D : Finset C) (p : P) :
    M.rates D p = -1 ∨ M.rates D p = 0 ∨ M.rates D p = 1 := by
  cases ho : M.owner p with
  | none => simpa [rates, ho] using M.values p
  | some c =>
    rw [M.center_rate D ho]
    split <;> split <;> norm_num

theorem neg_mono (h : D ⊆ E) (hn : M.rates D p = -1) :
    M.rates E p = -1 := by
  cases ho : M.owner p with
  | none => simpa [rates, ho] using hn
  | some c =>
    by_cases hc : c ∈ D
    · simpa only [rates, ho, ite_eq_left hc, ite_eq_left (h hc)] using hn
    simp [rates, ho, hc] at hn

theorem ready_mono (h : D ⊆ E) (hc : M.Ready D c) :
    M.Ready E c := fun q hq => M.neg_mono h (hc q hq)

theorem ready_of_run (run : M.Run D) (hc : c ∈ D) : M.Ready D c := by
  induction run with
  | start => simp at hc
  | @step D d _ _ hd ih =>
    apply M.ready_mono (Finset.subset_insert d D)
    rcases Finset.mem_insert.mp hc with he | h
    · exact he.symm ▸ hd
    exact ih h

/-- Any increase belongs to the selected mark of a decreasing center. -/
theorem le_or_selected (D : Finset C) (p : P) :
    M.rates D p ≤ M.base p ∨ ∃ c ∈ D, p = M.selected c := by
  cases ho : M.owner p with
  | none => simp [rates, ho]
  | some c =>
    by_cases hc : c ∈ D
    · by_cases he : p = M.selected c
      · exact Or.inr ⟨c,hc,he⟩
      exact Or.inl (by simp [rates, ho, hc, he, M.fresh _ _ ho])
    exact Or.inl (by simp [rates, ho, hc, M.fresh _ _ ho])

theorem turn_nonpos (run : M.Run D) (ht : M.turn p q) :
    M.rates D p + M.rates D q ≤ 0 := by
  rcases M.le_or_selected D p with hp | ⟨c,hc,rfl⟩
  · rcases M.le_or_selected D q with hq | ⟨c,hc,rfl⟩
    · exact (add_le_add hp hq).trans (M.nonpos p q ht)
    rw [M.ready_of_run run hc _ (M.symm _ _ ht), M.selected_rate, ite_eq_left hc]
    norm_num
  rw [M.ready_of_run run hc _ ht, M.selected_rate, ite_eq_left hc]
  norm_num

/-- A nonzero neutral turn, in particular a reached center's certificate,
is untouched by the rule. -/
theorem preserve_neutral (D : Finset C) (hp : M.base p ≠ 0)
    (he : M.base p + M.base q = 0) : M.rates D p + M.rates D q = 0 := by
  have hq : M.base q ≠ 0 := fun h => hp (by linarith)
  rw [M.unchanged D hp, M.unchanged D hq, he]

/-- Every dormant selection retains a neutral turn. If the center has
not started decreasing, failure of readiness supplies the partner. -/
theorem neutral (done : M.Finished D) (c : C) :
    ∃ q, M.turn (M.selected c) q ∧ M.rates D (M.selected c) + M.rates D q = 0 := by
  by_cases hc : c ∈ D
  · obtain ⟨q,hq⟩ := M.live c
    refine ⟨q,hq,?_⟩
    rw [M.selected_rate, ite_eq_left hc, M.ready_of_run done.1 hc q hq]
    norm_num
  by_contra ht
  apply hc
  apply done.2
  intro q hq
  have hs : M.rates D (M.selected c) = 0 := by simp [M.selected_rate,hc]
  rcases M.rates_values D q with h | h | h
  · exact h
  · exact (ht ⟨q,hq,by rw [hs,h,add_zero]⟩).elim
  · linarith [M.turn_nonpos done.1 hq]

theorem subset_finished (run : M.Run D) (done : M.Finished E) : D ⊆ E := by
  induction run with
  | start => exact Finset.empty_subset _
  | step _ _ ready ih => exact Finset.insert_subset (done.2 _ (M.ready_mono ih ready)) ih

/-- The selected set of decreasing centers does not depend on tie breaking. -/
theorem finish_unique (hD : M.Finished D) (hE : M.Finished E) : D = E :=
  Finset.Subset.antisymm (M.subset_finished hD.1 hE) (M.subset_finished hE.1 hD)

/-- Termination from any partial execution. Each step strictly shrinks
the set of as yet unprocessed centers. -/
theorem finish_from [Fintype C] (run : M.Run D) : ∃ E, D ⊆ E ∧ M.Finished E := by
  generalize he : Finset.univ \ D = A
  induction A using Finset.strongInductionOn generalizing D with
  | _ A ih =>
    subst A
    by_cases closed : ∀ c, M.Ready D c → c ∈ D
    · exact ⟨D,Finset.Subset.refl _,run,closed⟩
    have can : ∃ c, c ∉ D ∧ M.Ready D c := by
      by_contra hn
      exact closed (fun c h => by_contra fun hc => hn ⟨c,hc,h⟩)
    obtain ⟨c, hc, ready⟩ := can
    have hlt : Finset.univ \ insert c D ⊂ Finset.univ \ D := by
      refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert c D), ?_⟩
      intro h
      have e := h (show c ∈ Finset.univ \ D by simp [hc])
      simp at e
    obtain ⟨E,sub,done⟩ := ih _ hlt (.step run hc ready) rfl
    exact ⟨E,(Finset.subset_insert _ _).trans sub,done⟩

theorem finish [Fintype C] : ∃! D, M.Finished D := by
  obtain ⟨D,_,done⟩ := M.finish_from .start
  exact ⟨D,done,fun _ h => M.finish_unique h done⟩

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂} {X : Word m}
    {port : Fin m → P} {i : Fin m}

/-- The actual price direction at a gate. -/
def prices (D : Finset C) (port : Fin m → P) (X : Word m) : Prices 𝕂 m :=
  fun i => M.rates D (port i) * directionSign X i

theorem signed_price (D : Finset C) (port : Fin m → P) (X : Word m) (i : Fin m) :
    rate (M.prices D port X) X i = M.rates D (port i) := by
  cases h : X i <;> simp [rate, prices, directionSign, h]

theorem center_price (D : Finset C) (ho : M.owner (port i) = some c)
    (agrees : X i = true ↔ port i = M.selected c) :
    M.prices D port X i = if c ∈ D then -1 else 0 := by
  rw [prices, M.center_rate D ho, directionSign]
  by_cases hc : port i = M.selected c <;> by_cases hd : c ∈ D <;> simp [agrees, hc, hd]

/-- Initial inputs and outputs certify a selected reached mark by
a nonzero neutral turn. The rule supplies the other certificates. -/
def Certified (p : P) : Prop :=
  (∃ c, p = M.selected c) ∨
    (M.base p ≠ 0 ∧ ∃ q, M.turn p q ∧ M.base p + M.base q = 0)

theorem certified_neutral (done : M.Finished D) (hc : M.Certified p) :
    ∃ q, M.turn p q ∧ M.rates D p + M.rates D q = 0 := by
  rcases hc with ⟨c,rfl⟩ | ⟨hp,q,ht,he⟩
  · exact M.neutral done c
  exact ⟨q,ht,M.preserve_neutral D hp he⟩

/-- At each real gate all turn partners of a port are local. -/
def AtGate (port : Fin m → P) (S : Finset (Word m)) (F : Word m → 𝕂) (X : Word m) : Prop :=
  (∀ i j, Turn S F X i j → M.turn (port i) (port j)) ∧
  ∀ i q, M.turn (port i) q → ∃ j, q = port j ∧ Turn S F X i j

theorem local_neutral (done : M.Finished D) (gate : M.AtGate port S F X)
    (hc : M.Certified (port i)) :
    ∃ j, Turn S F X i j ∧
      rate (M.prices D port X) X i + rate (M.prices D port X) X j = 0 := by
  obtain ⟨q,ht,he⟩ := M.certified_neutral done hc
  obtain ⟨j,rfl,hj⟩ := gate.2 _ _ ht
  exact ⟨j,hj,by rw [M.signed_price, M.signed_price, he]⟩

/-- The completed rate assignment gives a positive local step and
preserves the zero witnesses up to and including the far endpoint. -/
theorem gate_motion (done : M.Finished D) (gate : M.AtGate port S F X)
    (h : Exchange S F) (hx : MaxWord S F X) {cap : 𝕂} (hc : 0 < cap) :
    ∃ t, 0 < t ∧ t ≤ cap ∧
      (∀ s, 0 ≤ s → s ≤ t →
        MaxWord S (motion F (M.prices D port X) s) X ∧
        ∀ i, (X i = true → M.Certified (port i)) →
          ∃ Y, MaxWord S (motion F (M.prices D port X) s) Y ∧ Y i = false) ∧
      (t = cap ∨ ∃ i j, Turn S (motion F (M.prices D port X) t) X i j ∧
        ¬ Turn S F X i j ∧ 0 < M.rates D (port i) + M.rates D (port j)) := by
  have hn (i j) (ht : Turn S F X i j) :
      rate (M.prices D port X) X i + rate (M.prices D port X) X j ≤ 0 := by
    rw [M.signed_price,M.signed_price]
    exact M.turn_nonpos done.1 (gate.1 i j ht)
  obtain ⟨t,ht,htc,keep,_,event⟩ := first_price_event h hx hn hc
  refine ⟨t,ht,htc,?_,by simpa only [M.signed_price] using event⟩
  intro s hs hst
  exact ⟨keep s hs hst,fun _ cert => zero_witness hx
    (fun hi => M.local_neutral done gate (cert hi)) (keep s hs hst)⟩

end Dormant
end TriangleFree.Search
