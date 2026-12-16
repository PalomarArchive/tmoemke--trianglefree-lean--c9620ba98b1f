-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.VisibleSafe
public import TriangleFree.DoubleTrack

@[expose] public section

/-! No projected rigid pair can contain the square of a path on fourteen
vertices, even as a non-induced subgraph. -/
namespace TriangleFree.Graph
open Visible

variable {n m : ℕ} (G : Graph n m)

def draw (P : Fin n → Fin n → Bool) : Word m :=
  fun i => P (G.edge i).1 (G.edge i).2

theorem paint_draw {M N : Word m} {R : Fin n → Fin n → Bool}
    (sym : ∀ x y, R x y = R y x) (incl : ∀ x y, R x y = true → G.unionAdj M N x y) :
    G.paint (G.draw R) = R := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [paint,decide_eq_true_eq]
  constructor
  · rintro ⟨i,h,e|e⟩ <;> unfold draw at h <;> rw [e] at h
    · exact h
    · exact (sym _ _).trans h
  · intro h
    have H (X : Word m) (g : G.paint X x y = true) :
        ∃ i, G.draw R i = true ∧ (G.edge i = (x,y) ∨ G.edge i = (y,x)) := by
      rw [paint,decide_eq_true_eq] at g
      obtain ⟨i,_,e⟩ := g
      refine ⟨i,?_,e⟩
      rcases e with e|e
      · simpa only [draw,e] using h
      · unfold draw; rw [e]; exact (sym _ _).trans h
    exact (incl x y h).elim (H M) (H N)

theorem paint_deg (M : Word m) : deg (G.paint M) = G.degree M :=
  funext fun x => (G.degree_paint M x).symm

theorem paint_good {M : Word m} (h : G.Feasible M) : Good (G.paint M) :=
  ⟨G.paint_symm M,G.paint_safe M h,by rw [G.paint_deg]; exact h.1⟩

variable {M N : Word m} {p : ℕ → Fin n}

theorem implant (a : G.Feasible M) (b : G.Feasible N) (T : Track (G.unionAdj M N) p)
    {u : ℕ → State} (h : Fits (G.paint M) p u) :
    ∃ C, G.Feasible C ∧ G.degree C = G.degree M ∧ G.paint C = patch (G.paint M) p u := by
  change Track (Union (G.paint M) (G.paint N)) p at T
  have A := G.paint_good a
  have B := G.paint_good b
  let R := patch (G.paint M) p u
  have E : G.paint (G.draw R) = R :=
    G.paint_draw (T.patch_sym u A.sym) (T.union_patch u)
  have D : G.degree (G.draw R) = G.degree M := by
    rw [← G.paint_deg, E, ← G.paint_deg M]
    exact T.patch_deg A B h
  refine ⟨G.draw R, G.feasible_of_safe _ ?_ ?_,D,E⟩
  · rw [D]; exact a.1
  · rw [E]; exact T.patch_safe A B h

theorem bit_opposite (c : Bool) : bit c + bit (!c) = 1 := by cases c <;> simp [bit]

theorem resplit (a : G.Feasible M) (b : G.Feasible N) (T : Track (G.unionAdj M N) p) :
    ¬ G.Rigid M N := by
  change Track (Union (G.paint M) (G.paint N)) p at T
  have A := G.paint_good a
  have B := G.paint_good b
  obtain ⟨u,h,i,d⟩ := replace_walk _ (T.read_legal A B)
  obtain ⟨U,hu,du,pu⟩ := G.implant a b T h
  obtain ⟨V,hv,dv,pv⟩ := G.implant b a T.swap (T.fits_inv A B h)
  have s : Split M N U V := by
    intro k
    rw [← G.paint_edge M k,← G.paint_edge N k,← G.paint_edge U k,
        ← G.paint_edge V k,pu,pv]
    let x := (G.edge k).1
    let y := (G.edge k).2
    by_cases c : Active p x y
    · have e := T.active_excl A B c
      obtain ⟨j,l,f⟩ := c
      rw [T.patch_on _ _ f,T.patch_on _ _ f,e,bit_opposite]
      simp only [shade, State.inv]
      split <;> exact (bit_opposite _).symm
    rw [patch_off _ _ c,patch_off _ _ c]
  intro rigid
  rcases rigid U V hu hv s du dv with rfl|v_eq
  · have g := T.write_read h i.val (by omega)
    rw [← pu] at g
    exact d g.symm
  · subst V
    have g := T.swap.write_read (T.fits_inv A B h) 0 (by decide)
    rw [← pv] at g
    change read (G.paint M) p 0 = (u 0).inv at g
    rw [h.1] at g
    have e := congrArg State.a g
    let c := (read (G.paint M) p 0).a
    change c = !c at e
    exact (show ∀ x : Bool, x ≠ !x by decide) c e

theorem no_chain (a : G.Feasible M) (b : G.Feasible N) (rigid : G.Rigid M N)
    (S : ℕ → Finset (Fin n)) : ¬ Chain (G.unionAdj M N) S := by
  intro C
  have sym (x y) : G.unionAdj M N x y → G.unionAdj M N y x := by
    rw [unionAdj,unionAdj,G.paint_symm M,G.paint_symm N]
    exact id
  have irr (x) : ¬ G.unionAdj M N x x := by simp [unionAdj,paint_irrefl]
  obtain ⟨q,hq⟩ := C.track sym irr
    (fun x s h => (union_card (G.paint_good a) (G.paint_good b) x s h).2)
  exact G.resplit a b hq rigid

end TriangleFree.Graph
