-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y a b : Word m × β} {K : G.Page} {d : ℚ}

theorem GoodPair.of_missing (h : Missing G x.1 i j) (no : ¬ P.Adj i j) :
    P.GoodPair x i j :=
  ⟨fun _ he good => (no ⟨_,he,good⟩).elim, fun _ _ _ _ _ g _ _ hg _ _ _ => h g hg⟩

theorem GoodPair.symm (h : P.GoodPair x i j) : P.GoodPair x j i := by
  refine ⟨fun t ht => h.1 t ht.symm, ?_⟩
  intro u hj hi e f g he hf hg K hk eq
  exact h.2 u hi.symm hj.symm f e g hf.symm he.symm hg.symm K hk (by rw [eq, insert_comm])

theorem GoodPair.self (P : Model G β) (x : Word m × β) (i : Fin n) : P.GoodPair x i i :=
  ⟨fun _ he => (he.ne rfl).elim, fun _ _ _ _ _ _ _ _ hg => (hg.ne rfl).elim⟩

theorem extra_symm (P : Model G β) (U : Finset (Fin n)) (x : Word m × β) (i j : Fin n) :
    P.extra U x i j = P.extra U x j i := by rw [extra, extra, P.rho_symm i j]

end TriangleFree.Forest.Model

namespace TriangleFree.Forest

theorem holes_symm {n : ℕ} (U : Finset (Fin n)) (i j : Fin n) : holes U i j = holes U j i := by
  rw [holes,holes,add_comm]

end TriangleFree.Forest
