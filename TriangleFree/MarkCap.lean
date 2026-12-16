-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkRespect
public import TriangleFree.MarkCreditBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}

def LocalRoom (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (X : Word m) : Prop :=
  ∀ K ∈ P.T, e ∈ K.val → ∀ i ∈ K.val, ∀ u v w, G.Links e u v → G.Links i u w →
    w ∈ T → X i = true → (P.fan T X e u).card ≤ 1

def BookHybrid (P : Model G β) (T : Finset (Fin n)) (M N : Word m) (e : Fin m)
    (J : Fin n → Fin m → Fin m → Prop) (X : Word m) : Prop :=
  P.Respects M N e J X ∧ P.LocalRoom T e X

end TriangleFree.Forest.Model
