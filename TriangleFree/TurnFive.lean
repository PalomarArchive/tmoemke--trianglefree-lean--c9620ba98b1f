-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnCoreBase
public import TriangleFree.TurnConflict
public import TriangleFree.EarRim

@[expose] public section

/-! A four-cycle with a universal hub cannot give a minimal obstruction.
A rim edge belongs to only one triangle. A turn at either of its ends
must therefore conflict on the spoke, forcing the other rim edge there
to have the very same color. -/
namespace TriangleFree.Turn
open Finset Graph.Visible
open scoped Classical
variable {α : Type} [DecidableEq α] {F : Family α} {P : Paint α}

theorem Proper.five_hub (good : Proper P F) (x : α) (N : Finset α)
    (eq : F.biUnion id = insert x N) (size : N.card = 4)
    (reg : ∀ y ∈ N, (N.filter (Edge F y)).card = 2)
    {y z u : α} (hy : y ∈ N) (hz : z ∈ N) (t : {y,z,u} ∈ F) : u = x := by
  have inside : u ∈ F.biUnion id := mem_biUnion.mpr ⟨_,t,by simp⟩
  rw [eq] at inside
  rcases mem_insert.mp inside with e|hu
  · exact e
  obtain ⟨p,_,onto,edges⟩ := rim_four (fun _ _ h => Edge.symm h)
    (fun _ h => h.1 rfl) size reg
  obtain ⟨i,rfl⟩ := (onto _).mp hy
  obtain ⟨j,rfl⟩ := (onto _).mp hz
  obtain ⟨k,rfl⟩ := (onto _).mp hu
  obtain ⟨a,b,c⟩ := good.edges t
  rw [edges] at a b c
  omega

theorem Bad.five {α : Type} [DecidableEq α] {F : Family α} {P : Paint α}
    (bad : Bad P F) (x : α) (N : Finset α) (eq : F.biUnion id = insert x N)
    (adj : ∀ y ∈ N, Edge F x y) (size : N.card = 4)
    (reg : ∀ y ∈ N, (N.filter (Edge F y)).card = 2) : False := by
  have force (y z : α) (hy : y ∈ N) (hz : z ∈ N) (e : Edge F y z) : P y x ≠ P y z := by
    intro same
    have mem : z ∈ N.filter (Edge F y) := mem_filter.mpr ⟨hz,e⟩
    have one : ((N.filter (Edge F y)).erase z).card = 1 := by
      rw [card_erase_of_mem mem,reg y hy]
    obtain ⟨w,only⟩ := card_eq_one.mp one
    have wmem : w ∈ (N.filter (Edge F y)).erase z := by rw [only]; simp
    obtain ⟨wz,hit⟩ := mem_erase.mp wmem
    obtain ⟨hw,f⟩ := mem_filter.mp hit
    have diff := bad.cap y x z w (adj y hy).symm e f (adj z hz).1 (adj w hw).1 wz.symm same
    obtain ⟨u,t⟩ := bad.toProper.core_triangle f
    have ux := bad.toProper.five_hub x N eq size reg hy hw t
    subst u
    rw [pair_comm w x] at t
    rcases bad.conflict t diff with ⟨a,aw,tri,ne⟩ | ⟨a,ax,tri,_⟩
    · have inside : a ∈ F.biUnion id := mem_biUnion.mpr ⟨_,tri,by simp⟩
      rw [eq] at inside
      have ha := (mem_insert.mp inside).resolve_left (bad.toProper.triple tri).2.2.symm
      have az : a ≠ z := by rintro rfl; exact ne same
      have arow : a ∈ (N.filter (Edge F y)).erase z :=
        mem_erase.mpr ⟨az,mem_filter.mpr ⟨ha,(bad.toProper.edges tri).2.1⟩⟩
      rw [only,mem_singleton] at arow
      exact aw arow
    · exact ax (bad.toProper.five_hub x N eq size reg hy hw tri)
  have inherit_color (y z : α) (hy : y ∈ N) (hz : z ∈ N) (e : Edge F y z) :
      P x y = P x z := by
    have h := force y z hy hz e
    have g := force z y hz hy e.symm
    rw [bad.sym z y] at g
    rw [bad.sym x y, bad.sym x z]
    cases a : P y x <;> cases b : P z x <;> cases c : P y z <;>
      first | rfl | exact (h (a.trans c.symm)).elim | exact (g (b.trans c.symm)).elim
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp (show 1 < (N.filter (Edge F y)).card by rw [reg y hy]; decide)
  obtain ⟨zN,yz⟩ := mem_filter.mp hz
  obtain ⟨wN,yw⟩ := mem_filter.mp hw
  exact bad.cap x y z w (adj y hy) (adj z zN) (adj w wN) yz.1 yw.1 zw
    (inherit_color y z hy zN yz) (inherit_color y w hy wN yw)

end TriangleFree.Turn
