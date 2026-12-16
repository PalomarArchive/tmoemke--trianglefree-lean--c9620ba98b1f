-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetBridge
public import TriangleFree.NetSmall
public import TriangleFree.NetDegrees
public import TriangleFree.NetBlocks

@[expose] public section

/-! Give the sign construction the actual component degree matrix.
A nontrivial fiber can be a visible block in either copy. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M N : DoubleWord n m}
    (π : DLink n m → Finset (DLink n m))

theorem fit_block (a : G.DoubleFeasible M) (d : G.DoubleFeasible N)
    (hi : Indecomposable G.doubleFamily M N) (b : Bool) (A : Finset (Fin n))
    (t : Tri (G.unionAdj (side M b) (side N b)) A)
    (fiber : ∀ e, π e = G.block b (G.unionAdj (side M b) (side N b)) A ↔
      e ∈ G.block b (G.unionAdj (side M b) (side N b)) A) :
    (univ.filter fun x => Odd (G.componentDegree M N π
      (G.block b (G.unionAdj (side M b) (side N b)) A) x)).card ≤ 2 := by
  let R := G.unionAdj (side M b) (side N b)
  have f : (univ.filter fun e => π e = G.block b R A) = G.block b R A := by
    ext e
    exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (fiber e)
  unfold componentDegree
  rw [f]
  exact G.block_sites M N b R A (G.block_degree M N b A)
    (G.visible_two (G.side_feasible a b) (G.side_feasible d b) (G.side_rigid a d hi b) t)

theorem fit_degree {X : Word m} {B : DoubleWord n m}
    (fiber : ∀ A, let R := G.unionAdj X (first B)
      Tri R A → ∀ e, π e = G.block false R A ↔ e ∈ G.block false R A)
    (A : Finset (Fin n)) (x : Fin n) :
    let R := G.unionAdj X (first B)
    Tri R A → G.componentDegree (G.double X) B π (G.block false R A) (false,x) =
      multi (G.paint X) (G.paint (first B)) (Link R A) (component R A) x := by
  intro R t
  have f : (univ.filter fun e => π e = G.block false R A) = G.block false R A := by
    ext e
    exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (fiber A t e)
  rw [componentDegree,f]
  simpa only [side,Bool.false_eq_true,ite_false,first_double] using
    G.block_degree (G.double X) B false A x

theorem partition_small (a : G.DoubleFeasible M) (d : G.DoubleFeasible N)
    (hi : Indecomposable G.doubleFamily M N) (c : Finset (DLink n m)) :
    (univ.filter fun x => Odd (G.componentDegree M N (G.partitionNet M N) c x)).card ≤ 2 := by
  by_cases ex : ∃ e, G.partitionNet M N e = c
  · obtain ⟨e,rfl⟩ := ex
    rcases G.partitionNet_cases M N e with single|⟨b,A,t,eq⟩
    · exact G.single_small M N _ e single
    · rw [eq]
      exact G.fit_block _ a d hi b A t (G.block_fiber M N b A t)
  exact G.empty_small M N _ c ex

end TriangleFree.Graph
