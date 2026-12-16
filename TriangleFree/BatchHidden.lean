-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchLower

@[expose] public section

/-!
Absorbed rows remain hidden at every later cut. On a funded stack
these rows retain strictly positive fees throughout a final price
change. Every row that vanishes must therefore have survived intact
from its insertion to the final segment.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Position W D K} {π : Fin n → Finset (GateKey m)}
    {T : X.L.Round k} {r : Port n m} {g : Finset (Port n m)} {R : Family n m}

theorem Step.no_reappearance (step : X.Step T Y r) (tail : Y.GateStack π Z)
    (active : g ∈ X.L.groups) (used : g ∉ T.untouched) :
    ∀ h ∈ Z.L.groups, h.image Z.B.frame.lab ≠ g.image X.B.frame.lab := by
  intro h hh eq
  have old : h.image Z.B.frame.lab ∈ X.H := eq.symm ▸ X.B.frame.old g active
  have mem : h.image Z.B.frame.lab ∈ Y.H := by
    rw [step.row]
    exact Finset.mem_insert_of_mem old
  obtain ⟨after,same⟩ := tail.keep_label hh mem
  have stay := step.untouched_of_old after (same.symm ▸ old)
  have prev := (T.mem_untouched.mp stay).1
  have label : h.image X.B.frame.lab = g.image X.B.frame.lab :=
    (Finset.image_congr (step.stable_label stay)).trans (same.trans eq)
  exact used (X.B.frame_inj prev active label ▸ stay)

theorem GateStack.hidden (path : X.GateStack π Z) (active : g ∈ X.L.groups)
    (lost : ¬(g ∈ Z.L.groups ∧ g.image X.B.frame.lab = g.image Z.B.frame.lab)) :
    ∀ h ∈ Z.L.groups, h.image Z.B.frame.lab ≠ g.image X.B.frame.lab := by
  obtain ⟨_,_,_,_,_,_,step,_,tail,mem,used,eq⟩ := path.lost_label active lost
  rw [eq]
  exact step.no_reappearance tail mem used

theorem GateStack.hidden_fee (path : X.GateStack π Z) (active : g ∈ X.L.groups)
    (lost : ¬(g ∈ Z.L.groups ∧ g.image X.B.frame.lab = g.image Z.B.frame.lab))
    {q A c} (act : Active Z.L Z.S Z.G q A c) :
    (Z.refresh act).payment.fee (g.image X.B.frame.lab) = Z.payment.fee (g.image X.B.frame.lab) :=
  ((Z.refresh act).payment.fixed _ (path.keep_row active) (path.hidden active lost)).trans
    (Z.payment.fixed _ (path.keep_row active) (path.hidden active lost)).symm

theorem GateStack.keep_vanishing (path : X.GateStack π Z) (funds : Z.FundedRows)
    (active : g ∈ X.L.groups) {q A c} (act : Active Z.L Z.S Z.G q A c)
    (zero : (Z.refresh act).payment.fee (g.image X.B.frame.lab) = 0) :
    g ∈ Z.L.groups ∧ g.image X.B.frame.lab = g.image Z.B.frame.lab := by
  by_contra lost
  rw [path.hidden_fee active lost act] at zero
  exact (funds _ (path.keep_row active)).ne' zero

theorem GateStack.keep_or_parent (path : X.GateStack π Z) (low : Lower R Z)
    (active : g ∈ X.L.groups) (out : g.image X.B.frame.lab ∉ R) :
    (g ∈ Z.L.groups ∧ g.image X.B.frame.lab = g.image Z.B.frame.lab) ∨
    ∃ a ∈ Z.H, a ∉ X.H ∧ a ∉ R ∧ Below (g.image X.B.frame.lab) a := by
  by_cases held : g ∈ Z.L.groups ∧ g.image X.B.frame.lab = g.image Z.B.frame.lab
  · exact .inl held
  obtain ⟨U,V,j,S,p,prev,step,_,tail,mem,used,eq⟩ := path.lost_label active held
  have parent : S.newRow U.B U.A U.c ∈ Z.H :=
    tail.subset (by rw [step.row]; exact Finset.mem_insert_self _ _)
  have under : Below (g.image X.B.frame.lab) (S.newRow U.B U.A U.c) := by
    rw [eq]
    exact step.below mem used
  exact .inr ⟨_,parent,fun old => step.new (prev.subset old),
    fun reserve => out (low _ (path.keep_row active) _ reserve under),under⟩

end TriangleFree.Search.Position
