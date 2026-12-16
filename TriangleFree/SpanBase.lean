-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPhysicalSlots
public import TriangleFree.WireGateRead
public import TriangleFree.WireCloseState

@[expose] public section

/-! A cut uses one group at each hub and one group per tree edge at
each exterior vertex. Groups depend only on the cut, so both readers
use the same rule even on different completions of a record. -/
namespace TriangleFree.Forest.Model.BookGates
open Graph Finset Wiring
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {H : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b : Fin n} {T : Finset (Fin n)} {own : Fin k → Fin n}
    {M : Word m} (J : P.BookGates T own a b)

def tipPos (v : Fin n) (b : Fin 2) : Fin (n+n) :=
  if b = 0 then Fin.castAdd n v else Fin.natAdd n v

@[simp] theorem tipPos_zero (v : Fin n) : tipPos v 0 = Fin.castAdd n v := rfl
@[simp] theorem tipPos_one (v : Fin n) : tipPos v 1 = Fin.natAdd n v := rfl

theorem tipPos_inj (v : Fin n) : Function.Injective (tipPos v) := by
  intro i j h
  have ne : Fin.castAdd n v ≠ Fin.natAdd n v := by
    intro eq
    have := congrArg Fin.val eq
    simp only [Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> first | rfl | exact False.elim (ne h) | exact False.elim (ne h.symm)

noncomputable def hubGroup (_J : P.BookGates T own a b) (ι : Fin k → Fin m) :=
  (P.removed T).image (fun i => Fin.castAdd 2 (ι i))

noncomputable def tipGroup (_J : P.BookGates T own a b) (ι : Fin k → Fin m)
    (e : ↥(P.treeEdges T)) :=
  (P.bookSpokes T (fun _ => true) e.val).image (fun i => Fin.castAdd 2 (ι i))

def hubBits (Z : J.panel.State) (v : ↥T) : Word 2 :=
  fun i => Z (.inr v) (Fin.natAdd k i)

def tipBits (Z : J.panel.State) (e : ↥(P.treeEdges T)) (v : Fin n) : Word 2 :=
  fun i => Z (.inl e) (tipPos v i)

noncomputable def hubSlot (ι : Fin k → Fin m) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n m) (v : ↥T) : Vec 2 :=
  R.slot x v.val (J.hubGroup ι) (J.hubBits Z v)

noncomputable def tipSlot (ι : Fin k → Fin m) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n m) (e : ↥(P.treeEdges T)) (v : Fin n) : Vec 2 :=
  R.slot x v (J.tipGroup ι e) (J.tipBits Z e v)

noncomputable def starSignal (ι : Fin k → Fin m) (R : G.TurnRule M)
    (Z : J.panel.State) (x : Transcript n m) : J.panel.Pin → ℚ
  | ⟨.inl e,j⟩ => Fin.append (fun v => J.tipSlot ι R Z x e v 0)
      (fun v => J.tipSlot ι R Z x e v 1) (j : Fin (n+n))
  | ⟨.inr v,j⟩ => Fin.append (fun _ => 0) (J.hubSlot ι R Z x v) (j : Fin (k+2))

variable (ι : Fin k → Fin m) (R : G.TurnRule M) (Z : J.panel.State) (x : Transcript n m)

theorem starSignal_hub (v : ↥T) (j : Fin 2) :
    J.starSignal ι R Z x (J.grid.hub v (Fin.natAdd k j)) = J.hubSlot ι R Z x v j := by
  simp only [BookPanel.hub,starSignal,Fin.append_right]

theorem starSignal_tip (e : ↥(P.treeEdges T)) (v : Fin n) (j : Fin 2) :
    J.starSignal ι R Z x (J.grid.book e (tipPos v j)) = J.tipSlot ι R Z x e v j := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp only [BookPanel.book,starSignal,tipPos_zero,tipPos_one,Fin.append_left,Fin.append_right]

end TriangleFree.Forest.Model.BookGates
