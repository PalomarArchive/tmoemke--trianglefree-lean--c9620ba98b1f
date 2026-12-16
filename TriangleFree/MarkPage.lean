-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookColor
public import TriangleFree.ForwardPrivate

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}

/-- A centered page visible in the union, even if its chord is red. -/
def Sight (P : Model G β) (T : Finset (Fin n)) (M N : Word m) (K : G.Page) : Prop :=
  K ∈ P.chords T (tint M N) ∧ ∀ i ∈ K.val, tint M N i = true

end TriangleFree.Forest.Model
