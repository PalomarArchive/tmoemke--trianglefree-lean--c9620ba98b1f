-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchSwapOrder

@[expose] public section

/-!
Visit identities are sufficient for transporting the reference signs,
gate maps and row labels. In particular the last disagreement is read
from the trace itself, even when its ambient layout has changed.
-/
namespace TriangleFree.Search.Layout.Round.SameVisit
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {L M : Layout (Port n m)} {T : L.Round k} {S : M.Round k}
    {b : Port n m ⊕ Port n m → Bool} (h : T.SameVisit S)

include h

theorem gate (old : T.AtGates) : S.AtGates := by
  unfold AtGates
  rw [← h.1,← h.2.1]
  exact old

theorem across (old : T.Across b) : S.Across b := by
  unfold Across
  rw [← h.1,← h.2.1]
  exact old

theorem last (old : T.Last b) : S.Last b := by
  intro i
  have eq := old i
  rw [T.C.wire] at eq
  rw [S.C.wire,← h.1,← h.2.1]
  exact eq

theorem away (p) : T.away p ↔ S.away p := by
  unfold Round.away off
  rw [h.1,h.2.1]

theorem fresh : T.fresh = S.fresh := by
  rcases T with ⟨⟨l,r,_,_,_,_⟩,v,_⟩
  rcases S with ⟨⟨a,b,_,_,_,_⟩,w,_⟩
  obtain ⟨rfl,rfl,rfl⟩ : l = a ∧ r = b ∧ v = w := h
  rfl

theorem sites (A : Assignment n m) (i) : T.sites A i = S.sites A i := by
  rcases T with ⟨⟨l,r,_,_,_,_⟩,v,_⟩
  rcases S with ⟨⟨a,b,_,_,_,_⟩,w,_⟩
  obtain ⟨rfl,rfl,rfl⟩ : l = a ∧ r = b ∧ v = w := h
  rfl

theorem renew (lab : Port n m → Test n m) (bits) :
    T.renew lab bits = S.renew lab bits := by
  rcases T with ⟨⟨l,r,_,_,_,_⟩,v,_⟩
  rcases S with ⟨⟨a,b,_,_,_,_⟩,w,_⟩
  obtain ⟨rfl,rfl,rfl⟩ : l = a ∧ r = b ∧ v = w := h
  rfl

theorem proj (A : Assignment n m) : T.proj A = S.proj A := by
  funext v
  unfold Round.proj
  rw [h.sites A v]

theorem dom (A : Assignment n m) (D : Domain n m) : T.dom A D = S.dom A D := by
  unfold Round.dom
  rw [h.proj]

theorem score (A : Assignment n m) (D : Domain n m) (G : Table n m ℝ) :
    T.score A D G = S.score A D G := by
  funext v
  unfold Round.score
  rw [h.sites]

end TriangleFree.Search.Layout.Round.SameVisit
