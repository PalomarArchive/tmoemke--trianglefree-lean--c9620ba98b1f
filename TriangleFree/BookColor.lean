-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardFrame
public import TriangleFree.SignPair

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}

def tint (M N : Word m) : Word m := fun e => M e || N e

def Leaf (P : Model G β) (T : Finset (Fin n)) (M N : Word m) (e : Fin m) (K : G.Page) : Prop :=
  K ∈ P.T ∧ (∀ i ∈ K.val, tint M N i = true) ∧ ∃ w ∉ T, ∃ u v f g, Frame K w u v e f g

end TriangleFree.Forest.Model
