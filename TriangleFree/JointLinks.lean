-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.JointInternal
public import TriangleFree.SpanJoint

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

variable (D : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (same : ∀ t, H.edge t = G.edge (ι t))

theorem route_outlet (q : J.panel.Pin) (h : J.panel.outlet q = some v) :
    (∃ (e : ↥(P.treeEdges T)) (j : Fin 2), v ∉ T ∧ q = J.grid.book e (tipPos v j)) ∨
    (∃ (i : ↥T) (j : Fin 2), v = i.val ∧ q = J.grid.hub i (Fin.natAdd m j)) := by
  rcases q with ⟨e|i,p⟩
  · left
    change J.grid.loc (.inl e) p = some v at h
    revert h
    refine Fin.addCases ?_ ?_ (p : Fin (n+n))
    · intro u h
      by_cases hu : u ∈ T
      · simp [BookPanel.loc,hu] at h
      have eq : u = v := by simpa [BookPanel.loc,hu] using h
      subst v
      exact ⟨e,0,hu,rfl⟩
    intro u h
    by_cases hu : u ∈ T
    · simp only [BookPanel.loc,Fin.append_right,hu,↓reduceIte,reduceCtorEq] at h
    have eq : u = v := by simpa only [BookPanel.loc,Fin.append_right,ite_eq_right hu,Option.some.injEq] using h
    subst v
    exact ⟨e,1,hu,rfl⟩
  right
  change J.grid.loc (.inr i) p = some v at h
  revert h
  refine Fin.addCases ?_ ?_ (p : Fin (m+2))
  · intro j h
    simp [BookPanel.loc] at h
  intro j h
  exact ⟨i,j,by simpa [BookPanel.loc] using h.symm,rfl⟩

include same in
theorem route_links :
    (J.routing ι R Z move).Links G M (J.layout D l ev) (fun _ => True) := by
  constructor
  · intro q _ h z _ x y c d
    obtain ⟨eq,sig⟩ := J.route_twin ι R Z move q h
    rw [eq] at d
    rw [d.restriction.trans c.restriction.symm,sig]
  intro q _ v h z ok x y c d
  change J.starSignal ι R Z y q = _
  rcases J.route_outlet q h with ⟨e,j,out,rfl⟩|⟨i,j,rfl,rfl⟩
  · rw [starSignal_tip,signal_tree,J.tree_tip ι R Z x e v out j,neg_neg]
    exact congrFun (J.tipSlot_joint R Z same e out ok c d).symm j
  rw [reader_hub,hubRead_right] at c
  rw [starSignal_hub,signal_hub,hub_right,neg_neg]
  exact congrFun (J.hubSlot_joint R Z ok c d).symm j

end BookGates

end TriangleFree.Forest.Model
