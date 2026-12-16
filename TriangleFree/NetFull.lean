-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetFit
public import TriangleFree.NetFirst
public import TriangleFree.NetSquare
public import TriangleFree.NetTest

@[expose] public section

/-! Only the first copy groups triangle edges. Every change in the
second copy and every change on a slack edge remains a singleton. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m) {M : Word m} {B : DoubleWord n m}

theorem first_small {U : DoubleWord n m} (a : G.DoubleFeasible U) (d : G.DoubleFeasible B)
    (hi : Indecomposable G.doubleFamily U B) (c : Finset (DLink n m)) :
    (univ.filter fun x => Odd (G.componentDegree U B (G.firstPartition U B) c x)).card ≤ 2 := by
  by_cases ex : ∃ e, G.firstPartition U B e = c
  · obtain ⟨e,rfl⟩ := ex
    rcases G.first_cases U B e with single|⟨A,t,eq⟩
    · exact G.single_small U B _ e single
    · rw [eq]
      exact G.fit_block _ a d hi false A t (G.first_fiber U B A t)
  exact G.empty_small U B _ c ex

theorem first_replay (a : G.Feasible M) (d : G.DoubleFeasible B)
    (hi : Indecomposable G.doubleFamily (G.double M) B) :
    ∃ tags, G.Replay (G.firstPartition (G.double M) B) (G.double M) B
      (G.decoded (G.double M) (G.encodeStar d tags)) ∧
      ∀ s, Query.Reports (G.encodeStar d tags) s → G.signOK (G.double M) s :=
  G.replay_encode _ (G.double_feasible a) d (G.first_small (G.double_feasible a) d hi)

theorem first_tests (hb : G.DoubleFeasible B) (tags : Fin n → Fin 8 → Fin 3)
    (replay : G.Replay (G.firstPartition (G.double M) B) (G.double M) B
      (G.decoded (G.double M) (G.encodeStar hb tags)))
    {s : Finset (Fin n × Star m)} (r : Query.Reports (G.encodeStar hb tags) s) :
    G.netOK M s ∧ G.squareOK M s := by
  have fiber : ∀ A, let R := G.unionAdj M (first B)
      Tri R A → ∀ e, G.firstPartition (G.double M) B e = G.block false R A ↔
        e ∈ G.block false R A := by
    intro A
    simpa only [first_double] using G.first_fiber (G.double M) B A
  refine ⟨G.netOK_of_fibers hb tags replay (G.fit_degree _ fiber) fiber r,
    G.squareOK_encode_of_single hb tags replay ?_ r⟩
  intro i
  simpa only [first_double] using G.first_singleton (G.double M) B i

end TriangleFree.Graph
