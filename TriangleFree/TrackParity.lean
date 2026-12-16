-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TrackLoad

@[expose] public section

/-! The two unprojected positions at a hub may be replaced by any
word of the correct parity. Positions at every other vertex are exact. -/
namespace TriangleFree.Forest.Model
open Graph Finset Wiring TurnPath TriangleFree.Dual
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {T : Finset (Fin n)} {e : Fin m} {v : Fin n}
    {X M : Word m} {B : Word (n+n)}

def trackHub (G : Graph n m) (e : Fin m) (v : Fin n) : Prop :=
  v = (G.edge e).1 ∨ v = (G.edge e).2

def trackPort (v : Fin n) (b : Fin 2) := if b = 0 then firstPort v else secondPort v

omit [Fintype β] in
theorem track_parity {r : ℕ} (X : Word r) (j : Fin r) :
    parity {j} X = ((X j).toNat : ZMod 2) := by
  simp only [parity,sum_singleton]
  cases X j <;> simp

omit [Fintype β] in
theorem track_even {x y : ℕ} (h : Even (x + y)) : (x : ZMod 2) = (y : ZMod 2) := by
  obtain ⟨k,hk⟩ := h
  have eq : (x : ZMod 2) + y = (k : ZMod 2) + k := by
    rw [← Nat.cast_add,hk,Nat.cast_add]
  have zero : (k : ZMod 2) + k = 0 := by
    exact (congrArg (fun z => z + (k : ZMod 2)) (ZMod.neg_eq_self_mod_two (k : ZMod 2)).symm).trans
      (neg_add_cancel _)
  rw [zero] at eq
  exact (eq_neg_of_add_eq_zero_left eq).trans (ZMod.neg_eq_self_mod_two _)

theorem Labels.track_hub (h : P.Labels T e X B) (hv : trackHub G e v) :
    let A := ParitySites.project (projectAt G e) B
    parity {firstPort v} A = (P.trackLoad T e v X : ZMod 2) ∧
      parity {secondPort v} A = 0 := by
  obtain ⟨off,even⟩ := project_hub G e B hv
  refine ⟨(track_parity _ _).trans ((track_even even).trans (track_even ?_)),?_⟩
  · rw [trackLoad,← add_assoc,← add_assoc]
    rcases hv with rfl|rfl
    · exact h.1
    exact h.2.1
  simp only [track_parity,off,Bool.toNat_false,Nat.cast_zero]

omit [Fintype β] in
theorem track_off (B : Word (n+n)) (hv : ¬ trackHub G e v) (b : Fin 2) :
    ParitySites.project (projectAt G e) B (trackPort v b) = B (trackPort v b) := by
  obtain ⟨hu,hv⟩ := not_or.mp hv
  unfold trackPort
  split
  · exact (project_off G e B hu hv).1
  exact (project_off G e B hu hv).2

theorem track_labels (W : Fin n → Word 2)
    (out : ∀ i, ¬ trackHub G e i → (∑ b, (W i b).toNat) = P.trackTips T e i X) :
    ∃ D, P.Labels T e X D ∧ ∀ i, ¬ trackHub G e i → ∀ b, D (trackPort i b) = W i b := by
  let D : Word (n+n) := Fin.append
    (fun i => if trackHub G e i then decide (Odd (P.trackLoad T e i X)) else W i 0)
    (fun i => if trackHub G e i then false else W i 1)
  have parity (i) (hi : trackHub G e i) :
      Even (Tag.units (Fin.append id id) D i + P.trackLoad T e i X) := by
    rw [Tag.units_pair]
    simp only [D,Fin.append_left,Fin.append_right,hi,↓reduceIte,Bool.toNat_false,add_zero]
    rw [Nat.even_iff]
    by_cases h : Odd (P.trackLoad T e i X)
    · rw [decide_eq_true h,Bool.toNat_true]
      have := Nat.odd_iff.mp h
      omega
    rw [decide_eq_false h,Bool.toNat_false]
    have := mt Nat.odd_iff.mpr h
    omega
  refine ⟨D,⟨?_,?_,?_⟩,?_⟩
  · simpa only [trackLoad,add_assoc] using parity (G.edge e).1 (.inl rfl)
  · simpa only [trackLoad,add_assoc] using parity (G.edge e).2 (.inr rfl)
  · intro i hu hv
    have away : ¬ trackHub G e i := not_or.mpr ⟨hu,hv⟩
    rw [Tag.units_pair]
    simpa only [D,Fin.append_left,Fin.append_right,away,↓reduceIte,Fin.sum_univ_two,
      trackTips] using out i away
  intro i hi b
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · change D (Fin.castAdd n i) = _
    simp only [D,Fin.append_left,ite_eq_right hi]
  change D (Fin.natAdd n i) = _
  simp only [D,Fin.append_right,ite_eq_right hi]

end TriangleFree.Forest.Model
