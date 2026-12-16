-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardTip
public import TriangleFree.ForwardSelect

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

noncomputable section

/-- A common set of hub loads and one actual bit and pair of spoke sets
per book. Occupancy outside the tree is computed from the chosen spokes. -/
structure Selection (G : Graph n m) where
  use : Fin n → Fin 3
  p : Fin m → Bool
  U : Fin m → Finset G.Page
  V : Fin m → Finset G.Page
  deriving Fintype

def LeafOn (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (K : G.Page) : Prop :=
  K ∈ P.T ∧ ∃ w ∉ T, ∃ f g, Frame K w (G.edge e).1 (G.edge e).2 e f g

structure Legal (P : Model G β) (T : Finset (Fin n)) (Y : Selection G) : Prop where
  leaf : ∀ e ∈ P.treeEdges T, ∀ K ∈ Y.U e ∪ Y.V e, P.LeafOn T e K
  left : ∀ e ∈ P.treeEdges T, (Y.U e).card + (Y.p e).toNat ≤ 2
  right : ∀ e ∈ P.treeEdges T, (Y.V e).card + (Y.p e).toNat ≤ 2
  parity : ∀ i ∈ T, Even ((∑ e ∈ P.treeEdges T,
    (countAt G i e * (Y.p e).toNat + arm G i e (Y.U e) (Y.V e))) + (Y.use i).val)

noncomputable def bookLoad (P : Model G β) (T : Finset (Fin n)) (Y : Selection G) (i : Fin n) : ℕ :=
  if i ∈ T then (Y.use i).val else ∑ e ∈ P.treeEdges T, tips e i (Y.U e) (Y.V e)

noncomputable def bookScore (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (Y : Selection G) : ℚ :=
  (∑ i ∈ T, P.assigned T own i / 2 * (Y.use i).val) +
    ∑ e ∈ P.treeEdges T, P.bookValue T own a b e (Y.p e) (Y.U e) (Y.V e)

noncomputable def books (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) : Occupancy n {Y : Selection G // P.Legal T Y} where
  load Y i := P.bookLoad T Y.val i
  score Y := P.bookScore T own a b Y.val
  nonneg _ _ := Nat.cast_nonneg _
  empty := by
    let Z : Selection G := ⟨fun _ => 0, fun _ => false, fun _ => ∅, fun _ => ∅⟩
    have hz : P.Legal T Z := by
      constructor <;> simp [Z,arm]
    refine ⟨⟨Z,hz⟩,?_,?_⟩
    · intro i
      simp [Z,bookLoad,tips]
    · simp [Z,bookScore,bookValue,bookPay,spokePay,bit]

end

end TriangleFree.Forest.Model
