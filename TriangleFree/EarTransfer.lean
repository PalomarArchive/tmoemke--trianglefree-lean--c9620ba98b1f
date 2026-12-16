-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EarTransferBase

@[expose] public section

/-! Any nontrivial local recoloring preserving both degree sequences
and all edge multiplicities destroys first-copy rigidity. -/
namespace TriangleFree.Graph
open Visible
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : Word m}

theorem implant_component (A : Finset (Fin n)) (X : Word m) (U : Fin n → Fin n → Bool)
    (hx : G.Feasible X) (inc : ∀ i j, G.paint X i j = true → G.unionAdj M N i j)
    (su : ∀ x y, U x y = U y x) (hu : Safe U)
    (du : ∀ x ∈ component (G.unionAdj M N) A,
      count U (Link (G.unionAdj M N) A) (component (G.unionAdj M N) A) x =
      count (G.paint X) (Link (G.unionAdj M N) A) (component (G.unionAdj M N) A) x) :
    ∃ B, G.Feasible B ∧ G.degree B = G.degree X ∧
      G.paint B = splice (G.unionAdj M N) A (G.paint X) U := by
  let R := G.unionAdj M N
  let F := splice R A (G.paint X) U
  have sym (x y) : R x y → R y x := by
    unfold R unionAdj
    rw [G.paint_symm M x y,G.paint_symm N x y]
    exact id
  have irr (x) : ¬ R x x := by simp [R,unionAdj,paint_irrefl]
  have pf : G.paint (G.draw F) = F :=
    G.paint_draw (splice_symm _ _ (G.paint_symm X) su) (splice_sub inc)
  have eq : G.degree (G.draw F) = G.degree X := by
    rw [← G.paint_deg,pf,← G.paint_deg X]
    exact splice_deg du
  refine ⟨_,G.feasible_of_safe _ ?_ ?_,eq,pf⟩
  · rw [eq]; exact hx.1
  · rw [pf]
    exact splice_safe sym irr inc (G.paint_safe X hx) hu

theorem ear_transfer (a : G.Feasible M) (b : G.Feasible N) (A : Finset (Fin n))
    (U V : Fin n → Fin n → Bool) (su : ∀ x y, U x y = U y x) (sv : ∀ x y, V x y = V y x)
    (hu : Safe U) (hv : Safe V)
    (split : ∀ x y, Link (G.unionAdj M N) A x y →
      bit (U x y) + bit (V x y) = bit (G.paint M x y) + bit (G.paint N x y))
    (du : ∀ x ∈ component (G.unionAdj M N) A,
      count U (Link (G.unionAdj M N) A) (component (G.unionAdj M N) A) x =
      count (G.paint M) (Link (G.unionAdj M N) A) (component (G.unionAdj M N) A) x)
    (dv : ∀ x ∈ component (G.unionAdj M N) A,
      count V (Link (G.unionAdj M N) A) (component (G.unionAdj M N) A) x =
      count (G.paint N) (Link (G.unionAdj M N) A) (component (G.unionAdj M N) A) x)
    (dm : ∃ x y, Link (G.unionAdj M N) A x y ∧ U x y ≠ G.paint M x y)
    (dn : ∃ x y, Link (G.unionAdj M N) A x y ∧ U x y ≠ G.paint N x y) :
    ¬ G.Rigid M N := by
  obtain ⟨X,hx,dx,px⟩ := G.implant_component A M U a (fun _ _ h => .inl h) su hu du
  obtain ⟨Y,hy,dy,py⟩ := G.implant_component A N V b (fun _ _ h => .inr h) sv hv dv
  have s : Split M N X Y := by
    intro i
    rw [← G.paint_edge M i,← G.paint_edge N i,← G.paint_edge X i,← G.paint_edge Y i,px,py]
    by_cases h : Link (G.unionAdj M N) A (G.edge i).1 (G.edge i).2
    · rw [splice_on h,splice_on h]; exact (split _ _ h).symm
    · rw [splice_off h,splice_off h]
  intro rigid
  rcases rigid _ _ hx hy s dx dy with eq|eq
  · obtain ⟨x,y,h,d⟩ := dm
    exact d (by rw [← splice_on (P := G.paint M) (U := U) h,← px,eq])
  · obtain ⟨x,y,h,d⟩ := dn
    have ve : V x y = G.paint M x y := by rw [← splice_on (P := G.paint N) (U := V) h,← py,eq]
    have t := split _ _ h
    rw [ve,add_comm (bit (U x y))] at t
    have q := add_left_cancel t
    exact d (by cases f : U x y <;> cases g : G.paint N x y <;> simp [f,g,bit] at q ⊢)

end TriangleFree.Graph
