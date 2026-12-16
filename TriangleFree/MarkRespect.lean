-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkNeed

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}

variable {J : Fin n → Fin m → Fin m → Prop} {X : Word m}

/-- A hybrid of a single book only synchronizes pairs on visible
prescribed pages through its tree edge. -/
def Respects (P : Model G β) (M N : Word m) (e : Fin m)
    (J : Fin n → Fin m → Fin m → Prop) (X : Word m) : Prop :=
  (∀ i, X i = M i ∨ X i = N i) ∧
  ∀ K ∈ P.T, e ∈ K.val → (∀ i ∈ K.val, tint M N i = true) →
    ∀ v i j, J v i j → i ∈ K.val → j ∈ K.val →
      (X i = M i ∧ X j = M j) ∨ (X i = N i ∧ X j = N j)

omit [Fintype β] in
theorem Respects.sub (r : P.Respects M N e J X) (i) (hi : X i = true) : tint M N i = true := by
  rcases r.1 i with h|h <;> simp [tint,← h,hi]

end TriangleFree.Forest.Model
