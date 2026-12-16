-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointRoute
public import TriangleFree.FoldPart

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

theorem route_twin (q : J.panel.Pin) (h : J.panel.outlet q = none) :
    (J.routing ι R Z move).read (J.panel.mate q) = (J.routing ι R Z move).read q ∧
      ∀ x, (J.routing ι R Z move).gateSignal x (J.panel.mate q) =
        -(J.routing ι R Z move).gateSignal x q := by
  rcases q with ⟨e|i,p⟩
  · change J.grid.loc (.inl e) p = none at h
    change (J.routing ι R Z move).read (J.grid.mate (J.grid.book e p)) =
        (J.routing ι R Z move).read (J.grid.book e p) ∧
      ∀ x, (J.routing ι R Z move).gateSignal x (J.grid.mate (J.grid.book e p)) =
        -(J.routing ι R Z move).gateSignal x (J.grid.book e p)
    revert h
    refine Fin.addCases ?_ ?_ (p : Fin (n+n))
    · intro i h
      have hi : i ∈ T := by
        change (Fin.append (fun j => if j ∈ T then none else some j)
          (fun j => if j ∈ T then none else some j) (Fin.castAdd n i)) = none at h
        rw [Fin.append_left] at h
        exact by_contra fun ih => by rw [ite_eq_right ih] at h; contradiction
      rw [J.grid.mate_left,dite_eq_left hi,reader_hub,hubRead_left,reader_tree]
      exact ⟨rfl,fun x => J.hub_left ι R Z x e ⟨i,hi⟩⟩
    intro i h
    have hi : i ∈ T := by
      change (Fin.append (fun j => if j ∈ T then none else some j)
        (fun j => if j ∈ T then none else some j) (Fin.natAdd n i)) = none at h
      rw [Fin.append_right] at h
      exact by_contra fun ih => by rw [ite_eq_right ih] at h; contradiction
    rw [J.grid.mate_right]
    refine ⟨rfl,fun x => ?_⟩
    rw [signal_tree,J.tree_right ι R Z x e i hi,neg_zero]
  change J.grid.loc (.inr i) p = none at h
  change (J.routing ι R Z move).read (J.grid.mate (J.grid.hub i p)) =
      (J.routing ι R Z move).read (J.grid.hub i p) ∧
    ∀ x, (J.routing ι R Z move).gateSignal x (J.grid.mate (J.grid.hub i p)) =
      -(J.routing ι R Z move).gateSignal x (J.grid.hub i p)
  revert h
  refine Fin.addCases ?_ ?_ (p : Fin (m+2))
  · intro e _
    rw [J.grid.mate_in]
    by_cases he : e ∈ P.treeEdges T
    · rw [dite_eq_left he,reader_tree,reader_hub,hubRead_left (e := ⟨e,he⟩)]
      refine ⟨rfl,fun x => ?_⟩
      rw [signal_tree,signal_hub,hub_left (e := ⟨e,he⟩),neg_neg]
    rw [dite_eq_right he]
    refine ⟨rfl,fun x => ?_⟩
    rw [signal_hub,hubSignal,Fin.append_left,dite_eq_right he,neg_zero]
  intro j h
  simp [BookPanel.loc] at h

end BookGates

end TriangleFree.Forest.Model
