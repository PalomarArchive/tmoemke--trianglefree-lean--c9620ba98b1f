-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetSquareTurn
public import TriangleFree.NetBlocks

@[expose] public section

/-!
The square sign check uses only newly selected singleton edges in the
first copy. It works for any partition preserving these singleton fibers.
The geometric claim that a particular square forces two such singletons
is a separate obligation.
-/
namespace TriangleFree.Graph
open Visible DoubleWord
variable {n m : ℕ} (G : Graph n m) {M : Word m} {B : DoubleWord n m}

theorem squareOK_encode_of_single {C : Type*} [Fintype C] [DecidableEq C] {π : DLink n m → C}
    (hb : G.DoubleFeasible B) (tags : Fin n → Fin 8 → Fin 3)
    (replay : G.Replay π (G.double M) B (G.decoded (G.double M) (G.encodeStar hb tags)))
    (single : ∀ i : Fin m, (¬∃ A, Tri (G.unionAdj M (first B)) A ∧
        (G.edge i).1 ∈ A ∧ (G.edge i).2 ∈ A) →
      ∀ e, π e = π (.inl (false,i)) → e = .inl (false,i))
    {s : Finset (Fin n × Star m)} (r : Query.Reports (G.encodeStar hb tags) s) :
    G.squareOK M s := by
  apply Replay.single_star hb tags replay r
  intro a i hi
  apply single i
  rintro ⟨A,t,l,u⟩
  exact hi.2.2.2 ⟨A,G.triangle_reported hb tags r hi.2.2.1 t l u,l,u⟩

theorem squareOK_encode (hb : G.DoubleFeasible B) (tags : Fin n → Fin 8 → Fin 3)
    (replay : G.Replay (G.partitionNet (G.double M) B) (G.double M) B
      (G.decoded (G.double M) (G.encodeStar hb tags)))
    {s : Finset (Fin n × Star m)} (r : Query.Reports (G.encodeStar hb tags) s) :
    G.squareOK M s := by
  refine G.squareOK_encode_of_single hb tags replay ?_ r
  intro i no
  apply G.partition_singleton (G.double M) B i
  rwa [G.first_double]

end TriangleFree.Graph
