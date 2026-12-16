-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnChecked
public import TriangleFree.WireOutcome

@[expose] public section

namespace TriangleFree.Graph
open Query Forest Stage Wiring Finset
open scoped Classical
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m}
    {T : Finset G.Page} {B : Stage n} {r : ℕ}
    {rep : (Model.mk (vacuous n) T w).Replacement B.model}
    {D : Panel n} {Z : D.State} {L : D.Layout G w}

/-- One choice for the removed books at one objective. The gate and
physical functions in the terminal region are supplied by install. -/
def Removed (G : Graph n m) (M : Word m) (w : Vec m) (T : Finset G.Page) : Prop :=
  ∃ (B : Stage n) (r : ℕ) (rep : (Model.mk (vacuous n) T w).Replacement B.model)
    (D : Panel n) (Z : D.State) (L : D.Layout G w)
    (Y : (BookPath.terminal B).State)
    (F : Assembly.Copy (atGraph G w T) B rep D Z L Y)
    (R : G.TurnRule M) (b : Assembly.Copy.Books D m),
    BookPath (atGraph G w T) B r rep ∧ Assembly (atGraph G w T) B r rep M () D Z L ∧
    Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y ∧
    R.Protects (B.model.T.image rep.page) ∧ F.Reduced R b

theorem Removed.plan (done : G.Removed M w T) (hm : G.Feasible M)
    (ne : T.Nonempty) (f : G.PricedForest M w T) :
    ∃ (g j : ℕ) (J : G.ChartPlan M w g j), J.Consistent ∧ ∀ i, J.Local i := by
  obtain ⟨_,_,_,_,_,_,_,F,R,b,path,h,ref,prot,reduced⟩ := done
  exact ⟨_,_,f.plan hm ne h (F.install_checked R b path hm ref prot reduced)⟩

/-- At every path there is already a fixed reference for the copied
gates and a protecting rule. This leaves only the reduced conditions. -/
theorem PricedForest.prepared (f : G.PricedForest M w T) (hm : G.Feasible M)
    (p : BookPath (atGraph G w T) B r rep) :
    ∃ (D : Panel n) (Z : D.State) (L : D.Layout G w)
      (Y : (BookPath.terminal B).State) (F : Assembly.Copy (atGraph G w T) B rep D Z L Y)
      (R : G.TurnRule M),
      Assembly (atGraph G w T) B r rep M () D Z L ∧
      Tile.Represents (separatedTile B.graph B.model.T B.model.w) (M ∘ rep.edge) Y ∧
      R.Protects (B.model.T.image rep.page) ∧
      (∀ b, F.Reduced R b → (F.install R b).Checked L M Z) := by
  obtain ⟨D,Z,L,h⟩ := f.wire hm p
  obtain ⟨Y,ref,⟨F⟩⟩ := h.terminal_copy
  obtain ⟨R,prot⟩ := p.retained_turns hm
  exact ⟨D,Z,L,Y,F,R,h,ref,prot,fun b => F.install_checked R b p hm ref prot⟩

theorem PricedForest.separated (f : G.PricedForest M w T) (hm : G.Feasible M)
    (ready : (Model.mk (vacuous n) T w).Ready)
    (sep : (atGraph G w T).Separated) : G.Removed M w T := by
  let A := atGraph G w T
  have p := BookPath.stop A (Stage.initial G w T) ready sep
  obtain ⟨cap,avoid⟩ := (G.feasible_iff_avoids M).mp hm
  have valid : A.model.Valid 0 (M,()) := ⟨fun K _ => avoid K (mem_univ _),cap⟩
  have top : A.model.pay (M,()) = A.model.opt 0 := (add_zero _).trans f.1.symm
  obtain ⟨Y,ref⟩ := Tile.read_all (separatedTile G T w)
    ((Separation.avoids_iff T M).mp valid.1)
  obtain ⟨R,prot⟩ := p.retained_turns hm
  obtain ⟨F,b,h⟩ := Assembly.Copy.stop_reduced A sep Y R
  exact ⟨A,0,.refl _,_,_,_,Y,F,R,b,p,.stop A M () valid top sep Y ref,ref,prot,h⟩

end TriangleFree.Graph
