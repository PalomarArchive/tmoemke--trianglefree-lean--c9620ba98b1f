-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarLift
public import TriangleFree.DoubleRead
public import TriangleFree.VisibleSpine
public import TriangleFree.VisibleLayer

@[expose] public section

/-! Reject two kinds of local evidence against rigidity. Subgraphs of
the true visible union inherit both exclusions. Consequently the
bounds hold whenever the reported edges are feasible. One spare
query suffices for feasibility on a positive transcript. -/
namespace TriangleFree.Graph
open Query DoubleWord Finset
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {B : DoubleWord n m}

structure Short (M N : Word m) : Prop where
  tips : ∀ x y, G.unionAdj M N x y → (G.tips M N x y).card ≤ 2
  stop : ∀ T, ¬Visible.Chain (G.unionAdj M N) T

theorem short_of_rigid {N : Word m} (hm : G.Feasible M) (hn : G.Feasible N)
    (r : G.Rigid M N) : G.Short M N :=
  ⟨fun _ _ => G.at_most_two hm hn r, G.no_chain hm hn r⟩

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
  · intro T c
    exact h.stop T ⟨c.card,fun i hi x hx y hy d => up _ _ (c.clique i hi x hx y hy d),
      c.next,c.far⟩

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
    (hm : G.Feasible M) (hn : G.Feasible N) {A : Finset (Fin n)}
    (tri : Visible.Tri (G.unionAdj M N) A) :
    (Visible.component (G.unionAdj M N) A).card ≤ 57 :=
  (Visible.full_component
    (fun x s r => (Visible.union_card (G.paint_good hm) (G.paint_good hn) x s r).2)
    h.stop tri).2

end TriangleFree.Graph
