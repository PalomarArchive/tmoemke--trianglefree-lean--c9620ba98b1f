-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCopyBase

@[expose] public section

namespace TriangleFree.Wiring.Separation
open Graph Finset
open scoped Classical
variable {n m k l : ℕ} {G : Graph n m}

/-- Extending a terminal gate coefficient by zero along an edge cut
gives the coefficient for the composed numbering. -/
theorem coeff_extend (T : Finset G.Page) (i : Index T)
    (f : Fin m → Fin k) (g : Fin k → Fin l) (w : Vec l) (inj : Function.Injective g) :
    Function.extend g (coeff T f (w ∘ g) i) (fun _ => 0) = coeff T (g ∘ f) w i := by
  funext e
  by_cases live : ∃ d, g d = e
  · obtain ⟨d,rfl⟩ := live
    rw [inj.extend_apply,coeff,coeff,← image_image]
    simp [inj.eq_iff]
  rw [Function.extend_apply' _ _ _ live,coeff,ite_eq_right]
  rintro h
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact live ⟨f j,hj⟩

end TriangleFree.Wiring.Separation

namespace TriangleFree.Forest.Stage.Assembly
open Graph Finset Wiring
open scoped Classical
variable {n : ℕ} {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {X : Word A.edges} {c : A.choices} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}

theorem terminal_copy (h : Assembly A B r rep X c D Z L) :
    ∃ Y : (separated B.graph B.model.T B.model.w).State,
      Tile.Represents (separatedTile B.graph B.model.T B.model.w) (X ∘ rep.edge) Y ∧
        Nonempty (Copy A B rep D Z L Y) := by
  induction h with
  | stop A X c _ _ sep Z read =>
    exact ⟨Z,read,⟨⟨id,Function.injective_id,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩⟩
  | @more A B S T a b d own k r H edge page R l ev C rep X c _ _ J U _ y _ D Z L _ ih =>
    obtain ⟨Y,ref,⟨tail⟩⟩ := ih
    refine ⟨Y,ref,⟨⟨fun i => Sum.inr (tail.gate i),Sum.inr_injective.comp tail.inj,
      tail.cell,tail.state,tail.loc,tail.empty,tail.sites,?_⟩⟩⟩
    intro i
    change Function.extend edge (L.coeff (tail.gate i)) (fun _ => 0) = _
    rw [tail.coeff]
    exact Separation.coeff_extend B.model.T i rep.edge edge A.model.w C.inj

end TriangleFree.Forest.Stage.Assembly
