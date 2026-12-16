-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchFill
public import TriangleFree.BranchStage

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y a b : Word m × β} {K : G.Page} {d : ℚ}

variable {V : Finset (Fin n)} {W B L : ℚ}

noncomputable def lengthSum (P : Model G β) (V : Finset (Fin n)) : ℚ :=
  ∑ e ∈ P.treeEdges V, (P.q e + P.rebate (G.edge e).1 (G.edge e).2)

theorem Route.distance (r : P.Route i j V W B L) (l : P.Laws) :
    P.rho i j = (P.z i + P.z j - P.lengthSum V) / 2 := by
  induction r with
  | point i =>
    have none := P.treeEdges_singleton i
    rw [P.rho_self,lengthSum,none,sum_empty]
    ring
  | @step i p j V W B L e h good out tail ih =>
    have t := tail.head_tip l h good out
    have eq : P.rebate (G.edge e).1 (G.edge e).2 = P.rebate i p := by
      rcases h with h|h
      · rw [h]
      · simpa only [h] using P.rebate_symm p i
    have cost := (Route.step h good out tail).exact_loss l
    rw [sum_insert out] at cost
    have old := tail.exact_loss l
    have add := t.cost
    unfold fee at add
    unfold lengthSum at ih ⊢
    rw [t.treeEdges_eq,sum_insert t.edge_out,erase_insert out,eq]
    linarith only [ih,cost.1,cost.2.1,old.1,old.2.1,add]

/-- Monetary form of the subtree lemma for the actual path insertion.
For a hit the charge is the gain of that particular page. -/
theorem Tree.pair_value (t : P.Tree U) (l : P.Laws) (ev : P.EvenExchange)
    (r : P.Route i j V W B L) (sub : V ⊆ U) (hx : P.Valid (holes U i j) x) :
    let base := P.opt (del U) + (P.z i + P.z j - P.lengthSum V) / 2
    (P.ClearPath V x → P.pay x ≤ base) ∧
    ∀ e, G.Links e i j → P.Eligible e → x.1 e = false → ∀ K, P.Hit x e K →
      P.pay x ≤ base + P.gain K := by
  dsimp only
  rw [← r.distance l]
  obtain ⟨safe,hit⟩ := (t.subtree l ev).2 i (sub r.first) j (sub r.last)
  constructor
  · intro c
    have le := safe x hx (r.good l c)
    unfold extra at le
    linarith
  · intro e h g m K hk
    have le := hit x hx e h g m K hk
    unfold extra at le
    linarith

end TriangleFree.Forest.Model
