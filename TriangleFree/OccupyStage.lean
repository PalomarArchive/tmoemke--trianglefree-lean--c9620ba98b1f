-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.OccupyNetwork
public import TriangleFree.OccupyStack
public import TriangleFree.ShiftCritical
public import TriangleFree.PageInduction
public import TriangleFree.ForestBarrier
public import TriangleFree.ForestLeaf
public import TriangleFree.PageSquare
public import TriangleFree.PageNegative

@[expose] public section

/-! Composition and descent. A local step may add a new gate system.
The accumulated occupancy admits exchange even when many of the systems
compete for the same vertex. Existence of a valid replacement at each
overlap remains a hypothesis of the reduction. -/
namespace TriangleFree.Forest
open Graph Finset
variable {n m : ℕ}

theorem Barrier.no_encoding (l : ℕ) : ¬Nonempty (Tag.Encoding Barrier.P.O l) := by
  rintro ⟨p⟩
  exact Barrier.fails (Barrier.P.encoded_exchange p).1

namespace Stage
variable {A : Stage n}

def Valued (A : Stage n) : Prop := ∃ l, Nonempty (Tag.Encoding A.model.O l)

theorem initial (G : Graph n m) (w : Vec m) (T : Finset G.Page) :
    (atGraph G w T).Valued := ⟨0,⟨Tag.blank n⟩⟩

def add (A : Stage n) (H : Graph n m) (T : Finset H.Page) (w : Vec m)
    {β : Type} [Fintype β] (O : Occupancy n β) : Stage n where
  edges := m
  graph := H
  choices := A.choices × β
  model := ⟨Tag.stack A.model.O O,T,w⟩

theorem Valued.add (h : A.Valued) (H : Graph n m) (T : Finset H.Page) (w : Vec m)
    {β : Type} [Fintype β] {O : Occupancy n β} {l : ℕ} (p : Tag.Encoding O l) :
    (A.add H T w O).Valued := by
  obtain ⟨k,⟨q⟩⟩ := h
  exact ⟨k+l,⟨q.stack p⟩⟩

theorem Valued.rules (h : A.Valued) (ready : A.model.Ready) :
    A.model.Laws ∧ A.model.EvenExchange ∧ A.model.SharedBound ∧
      Model.Acyclic A.model.Adj := by
  obtain ⟨_,⟨p⟩⟩ := h
  obtain ⟨laws,ex,bound,forest,_⟩ := ready.encoded_laws p
  exact ⟨laws,ex,bound,forest⟩

def LocalStep (A : Stage n) : Prop :=
  ∃ (d : ℕ) (H : Graph n d) (T : Finset H.Page) (w : Vec d)
    (β : Type) (_ : Fintype β) (O : Occupancy n β) (l : ℕ),
    Nonempty (Tag.Encoding O l) ∧
      ∃ rep : A.model.Replacement (A.add H T w O).model, rep.Deletes

def CanReplace (n : ℕ) : Prop :=
  ∀ A : Stage n, A.Valued → A.model.Ready → A.model.Laws → A.model.EvenExchange →
    ¬A.Separated → A.LocalStep

theorem CanReplace.progress (step : CanReplace n) : Progress (Valued (n := n)) := by
  intro A h ready overlap
  obtain ⟨laws,ex,_⟩ := h.rules ready
  obtain ⟨d,H,T,w,β,b,O,l,⟨p⟩,rep,strict⟩ := step A h ready laws ex overlap
  exact ⟨A.add H T w O,h.add H T w p,rep,strict⟩

theorem reduce_valued {G : Graph n m} {M : Word m} {w : Vec m}
    (hw : Best G.family w M) (hc : G.Covered M w) (step : CanReplace n) :
    ∃ (T : Finset G.Page) (B : Stage n) (k : ℕ), Chain Valued (atGraph G w T) B k ∧
      B.model.T.card + k ≤ T.card ∧ B.Separated ∧ B.Valued ∧ B.model.Ready ∧
      B.model.Laws ∧ B.model.EvenExchange ∧ B.model.opt 0 = value w M ∧
      ∃ rep : (Model.mk (vacuous n) T w).Replacement B.model,
        (∀ L ∈ B.model.T, (Model.mk (vacuous n) T w).gain (rep.page L) ≤ B.model.gain L) ∧
        ∀ X ∈ ties G.family M w, ∃ y, B.model.Valid 0 y ∧
          B.model.pay y = value w M ∧ y.1 = X ∘ rep.edge := by
  obtain ⟨T,B,k,path,bound,sep,h,ready,opt,rep⟩ :=
    reduce_graph hw hc (fun T _ => initial G w T) step.progress
  obtain ⟨laws,ex,_⟩ := h.rules ready
  exact ⟨T,B,k,path,bound,sep,h,ready,laws,ex,opt,rep⟩

end Stage
end TriangleFree.Forest
