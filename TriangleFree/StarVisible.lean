-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarLift
public import TriangleFree.DoubleRead
public import TriangleFree.VisibleSpine
public import TriangleFree.VisibleLayer
public import TriangleFree.VisibleThirteen

@[expose] public section

/-! A restriction can only split visible components, so the two size bounds survive. -/
namespace TriangleFree.Graph
open Query DoubleWord Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {B : DoubleWord n m}

structure Short (M N : Word m) : Prop where
  tips : ∀ x y, G.unionAdj M N x y → (G.tips M N x y).card ≤ 2
  bound13 : ∀ A, Visible.Tri (G.unionAdj M N) A → (Visible.component (G.unionAdj M N) A).card ≤ 13

theorem short_of_rigid {N : Word m} (hm : G.Feasible M) (hn : G.Feasible N)
    (r : G.Rigid M N) : G.Short M N :=
  ⟨fun _ _ => G.at_most_two hm hn r,
    fun _ => G.visible_thirteen hm hn r⟩

theorem Short.restrict {G : Graph n m} {N X : Word m} (h : G.Short M N)
    (sub : ∀ i, X i = true → N i = true) : G.Short M X := by
  have up (x y) (e : G.unionAdj M X x y) : G.unionAdj M N x y := by
    refine e.imp_right fun a => ?_
    simp only [paint,decide_eq_true_eq] at a ⊢
    obtain ⟨i,hi,he⟩ := a
    exact ⟨i,sub i hi,he⟩
  constructor
  · intro x y e
    apply le_trans _ (h.tips x y (up _ _ e))
    apply card_le_card
    intro z hz
    obtain ⟨a,b⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,up _ _ a,up _ _ b⟩
  · have liftTri (A) (t : Visible.Tri (G.unionAdj M X) A) :
        Visible.Tri (G.unionAdj M N) A :=
      ⟨t.1,fun x hx y hy d => up _ _ (t.2 x hx y hy d)⟩
    intro A t
    apply le_trans _ (h.bound13 A (liftTri A t))
    apply card_le_card
    intro x hx
    obtain ⟨B,⟨k,T,r⟩,hx⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,B,⟨k,T,r.src,r.dst,
      fun i hi => liftTri _ (r.all i hi),r.next⟩,hx⟩

theorem short_encode (hm : G.Feasible M) (hb : G.DoubleFeasible B)
    (rigid : G.Rigid M (first B)) (tags : Fin n → Fin 8 → Fin 3)
    {s : Finset (Fin n × Star m)} (r : Reports (G.encodeStar hb tags) s) :
    G.Short M (reported s) := by
  apply (G.short_of_rigid hm hb.left rigid).restrict
  intro i hi
  obtain ⟨v,a,ha,sel⟩ := (reported_iff i).mp hi
  rw [← r v a ha] at sel
  exact ((G.mem_starEdges (first B) v i).mp sel).2

theorem Short.bound {G : Graph n m} {N : Word m} (h : G.Short M N)
    (_hm : G.Feasible M) (_hn : G.Feasible N) {A : Finset (Fin n)}
    (tri : Visible.Tri (G.unionAdj M N) A) :
    (Visible.component (G.unionAdj M N) A).card ≤ 13 :=
  h.bound13 A tri

end TriangleFree.Graph
