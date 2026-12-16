-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnAuxRoute

@[expose] public section

namespace TriangleFree.Graph
open Wiring Wiring.Panel Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {x y z : Transcript n m}
    {U V : Finset (Fin n)}
variable {G} (D : Panel n)
open Wiring.Panel.Routing

namespace TurnRule
variable (R : G.TurnRule M)
    (source : D.Pin → D.I) (send : D.I → D.I → Transcript n m → ℚ)
    (firstSignal firstIncidence : Transcript n m → D.Pin → ℚ)
    {w : Vec m} (L : D.Layout G w)

def Wire (P : D.Routing G) (L : D.Layout G w) (M : Word m) (p : (D.complete G).Pin) : Prop :=
  ∀ z, G.Admissible M z → ∀ x y, (P.charts L M).Sees (P.reader p) x z →
    (P.charts L M).Sees (P.reader ((D.complete G).mate p)) y z →
    P.signal y ((D.complete G).mate p) = -P.signal x p

theorem Wire.reverse {D : Panel n} {P : D.Routing G} {L : D.Layout G w}
    {p : (D.complete G).Pin} (h : Wire D P L M ((D.complete G).mate p)) :
    Wire D P L M p := by
  intro z ok x y left right
  have eq := h z ok y x right
  rw [(D.complete G).inv p] at eq
  rw [eq left,neg_neg]

theorem auxiliary_wire (p : (auxiliary G).Pin) :
    Wire D (R.extendRouting D source send firstSignal firstIncidence) L M
      ⟨rest D p.1,p.2⟩ := by
  intro z ok x y left right
  let a : (D.doubled G).Pin := ⟨.inr p.1,p.2⟩
  have here : (D.doubled G).outlet a = some (G.auxPlace p) := G.aux_outlet p
  have eq : (D.complete G).mate ⟨rest D p.1,p.2⟩ =
      (D.doubled G).sitePin (G.auxPlace p) ((D.doubled G).pinNumber a) := by
    change (D.doubled G).closeMate ((D.doubled G).originalPin a) = _
    rw [closeMate_original,here]
  rw [eq] at right ⊢
  change G.Completed M ∅ {Layout.site (G.auxPlace p)} y z at right
  rw [G.aux_site] at right
  rw [R.signal_site,ite_eq_left here]
  exact R.auxiliary_pair p left right ok
    (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))

theorem first_internal (p : D.Pin) (inside : D.outlet p = none)
    (opp : ∀ z, G.Admissible M z → ∀ x y,
      G.Completed M (L.B (source p)) (L.C (source p)) x z →
      G.Completed M (L.B (source (D.mate p))) (L.C (source (D.mate p))) y z →
      firstSignal y (D.mate p) = -firstSignal x p) :
    Wire D (R.extendRouting D source send firstSignal firstIncidence) L M
      ⟨first G p.1,p.2⟩ := by
  intro z ok x y left right
  let a : (D.doubled G).Pin := ⟨.inl p.1,p.2⟩
  have here : (D.doubled G).outlet a = none := by
    change (D.outlet p).map (Fin.castAdd n) = none
    rw [inside]; rfl
  have eq : (D.complete G).mate ⟨first G p.1,p.2⟩ =
      (⟨first G (D.mate p).1,(D.mate p).2⟩ : (D.complete G).Pin) := by
    change (D.doubled G).closeMate ((D.doubled G).originalPin a) = _
    rw [closeMate_original,here]
    rfl
  rw [eq] at right ⊢
  exact opp z ok x y left right

theorem first_external (p : D.Pin) (v : Fin n) (atSite : D.outlet p = some v)
    (opp : ∀ z, G.Admissible M z → ∀ x y,
      G.Completed M (L.B (source p)) (L.C (source p)) x z →
      G.Completed M ∅ {v} y z → firstIncidence y p = -firstSignal x p) :
    Wire D (R.extendRouting D source send firstSignal firstIncidence) L M
      ⟨first G p.1,p.2⟩ := by
  intro z ok x y left right
  let a : (D.doubled G).Pin := ⟨.inl p.1,p.2⟩
  have here : (D.doubled G).outlet a = some (Fin.castAdd n v) := by
    change (D.outlet p).map (Fin.castAdd n) = _
    rw [atSite]; rfl
  have eq : (D.complete G).mate ⟨first G p.1,p.2⟩ =
      (D.doubled G).sitePin (Fin.castAdd n v) ((D.doubled G).pinNumber a) := by
    change (D.doubled G).closeMate ((D.doubled G).originalPin a) = _
    rw [closeMate_original,here]
  rw [eq] at right ⊢
  change G.Completed M ∅ {Layout.site (Fin.castAdd n v)} y z at right
  rw [Layout.site,Fin.addCases_left] at right
  rw [R.signal_site,ite_eq_left here]
  exact opp z ok x y left right

end TurnRule
end TriangleFree.Graph
