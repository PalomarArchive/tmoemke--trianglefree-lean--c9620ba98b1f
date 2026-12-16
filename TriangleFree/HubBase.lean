-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AssignExists
public import TriangleFree.AdjustPair

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}

open scoped Classical

def Shared (P : Model G β) (e : Fin m) : Prop :=
  ∃ K ∈ P.T, ∃ L ∈ P.T, K ≠ L ∧ e ∈ K.val ∧ e ∈ L.val

structure Spine (P : Model G β) (S : Finset (Fin n)) : Prop where
  tree : P.Tree S
  big : 1 < S.card
  all : ∀ e ∈ P.treeEdges S, P.Shared e
  closed : ∀ e u v, G.Links e u v → P.Shared e → u ∈ S → v ∈ S

def Kept (P : Model G β) (S : Finset (Fin n)) (a b : Fin n) (e : Fin m) : Prop :=
  P.Eligible e ∧ (∃ h ∈ P.treeEdges S, ∃ K ∈ P.T, e ∈ K.val ∧ h ∈ K.val) ∧
    ∀ K ∈ P.T, e ∈ K.val → P.pagePrice a b K ≤ P.budget a b e

noncomputable def hubs (P : Model G β) (S : Finset (Fin n)) (a b : Fin n) : Finset (Fin n) :=
  S ∪ univ.filter (fun k => ∃ p ∈ S, ∃ e, G.Links e k p ∧ P.Kept S a b e)

theorem Shared.strong (h : P.Shared e) (l : P.Laws) : P.Strong e := by
  obtain ⟨_,hk,_,hl,ne,ek,el⟩ := h
  exact P.shared_strong l.exchange l.pages hk hl ne ek el

theorem hubs_mem (P : Model G β) (S : Finset (Fin n)) (a b i : Fin n) :
    i ∈ P.hubs S a b ↔ i ∈ S ∨ ∃ p ∈ S, ∃ e, G.Links e i p ∧ P.Kept S a b e := by
  simp [hubs]

theorem sub_hubs (P : Model G β) (S : Finset (Fin n)) (a b : Fin n) :
    S ⊆ P.hubs S a b := fun i hi => (P.hubs_mem S a b i).mpr (.inl hi)

end TriangleFree.Forest.Model
