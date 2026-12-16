-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointBase
public import TriangleFree.FoldBase
public import TriangleFree.SpanBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring Query
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {S T U V W : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {ι : Fin m → Fin k} {R : G.TurnRule M}
    {a b i u v w : Fin n} {own : Fin m → Fin n} {d e f j : Fin m} {K : H.Page}
    {J : P.BookGates T own a b} {Z : J.panel.State}

namespace BookGates
open Stage.Assembly.Copy
variable (J : P.BookGates T own a b) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (Z : J.panel.State) (move : J.panel.I → J.panel.I → Transcript n k → ℚ)

/-- At hubs, use the book's projected parity coordinate. At private tips
use the two slots from the common physical reader. -/
noncomputable def treeSignal (x : Transcript n k) (e : ↥(P.treeEdges T)) : Vec (n+n) :=
  Fin.append (fun i => if i ∈ T then ∑ j : Fin m, (P.hubTerm T ι R x e.val i j : ℚ)
    else -J.tipSlot ι R Z x e i 0)
    (fun i => if i ∈ T then 0 else -J.tipSlot ι R Z x e i 1)

noncomputable def hubSignal (x : Transcript n k) (i : ↥T) : Vec (m+2) :=
  Fin.append (fun e => if he : e ∈ P.treeEdges T then
    -J.treeSignal ι R Z x ⟨e,he⟩ (Fin.castAdd n i.val) else 0)
    (fun b => -J.hubSlot ι R Z x i b)

noncomputable def hubRead (_J : P.BookGates T own a b) (i : ↥T) : Fin (m+2) → P.BookIndex T :=
  Fin.append (fun e => if he : e ∈ P.treeEdges T then .inl ⟨e,he⟩ else .inr i)
    (fun _ => .inr i)

noncomputable def routing : Books J.panel k where
  read
    | ⟨.inl e,_⟩ => .inl e
    | ⟨.inr i,p⟩ => J.hubRead i p
  move := move
  gateSignal x
    | ⟨.inl e,p⟩ => J.treeSignal ι R Z x e p
    | ⟨.inr i,p⟩ => J.hubSignal ι R Z x i p
  starSignal := J.starSignal ι R Z

theorem tree_left (x : Transcript n k) (e : ↥(P.treeEdges T)) (i : Fin n) (hi : i ∈ T) :
    J.treeSignal ι R Z x e (Fin.castAdd n i) = ∑ j, (P.hubTerm T ι R x e.val i j : ℚ) := by
  rw [treeSignal,Fin.append_left,ite_eq_left hi]

theorem tree_right (x : Transcript n k) (e : ↥(P.treeEdges T)) (i : Fin n) (hi : i ∈ T) :
    J.treeSignal ι R Z x e (Fin.natAdd n i) = 0 := by
  rw [treeSignal,Fin.append_right,ite_eq_left hi]

theorem tree_tip (x : Transcript n k) (e : ↥(P.treeEdges T)) (i : Fin n) (hi : i ∉ T)
    (j : Fin 2) : J.treeSignal ι R Z x e (tipPos i j) = -J.tipSlot ι R Z x e i j := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp only [treeSignal,tipPos_zero,tipPos_one,Fin.append_left,Fin.append_right,ite_eq_right hi]

theorem hub_left (x : Transcript n k) (e : ↥(P.treeEdges T)) (i : ↥T) :
    J.hubSignal ι R Z x i (Fin.castAdd 2 e.val) = -J.treeSignal ι R Z x e (Fin.castAdd n i.val) := by
  rw [hubSignal,Fin.append_left,dite_eq_left e.property]

theorem hub_right (x : Transcript n k) (i : ↥T) (j : Fin 2) :
    J.hubSignal ι R Z x i (Fin.natAdd m j) = -J.hubSlot ι R Z x i j := by
  rw [hubSignal,Fin.append_right]

theorem reader_tree (e : ↥(P.treeEdges T)) (p : Fin (n+n)) :
    (J.routing ι R Z move).read (J.grid.book e p) = .inl e := rfl

theorem reader_hub (i : ↥T) (p : Fin (m+2)) :
    (J.routing ι R Z move).read (J.grid.hub i p) = J.hubRead i p := rfl

theorem hubRead_left (e : ↥(P.treeEdges T)) (i : ↥T) :
    J.hubRead i (Fin.castAdd 2 e.val) = .inl e := by
  rw [hubRead,Fin.append_left,dite_eq_left e.property]

theorem hubRead_right (i : ↥T) (j : Fin 2) : J.hubRead i (Fin.natAdd m j) = .inr i := by
  rw [hubRead,Fin.append_right]

theorem signal_tree (x : Transcript n k) (e : ↥(P.treeEdges T)) (p : Fin (n+n)) :
    (J.routing ι R Z move).gateSignal x (J.grid.book e p) = J.treeSignal ι R Z x e p := rfl

theorem signal_hub (x : Transcript n k) (i : ↥T) (p : Fin (m+2)) :
    (J.routing ι R Z move).gateSignal x (J.grid.hub i p) = J.hubSignal ι R Z x i p := rfl

end BookGates

end TriangleFree.Forest.Model
