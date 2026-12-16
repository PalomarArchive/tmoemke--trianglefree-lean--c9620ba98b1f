-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustAttach

@[expose] public section

/-! Marginal deletion prices along a path and at an adjoining tip. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v x : Fin n} {U : Finset (Fin n)}

theorem Laws.first_loss (l : P.Laws) (ev : P.EvenExchange) (ba : P.Adj b a)
    (au : P.Adj a u) (bu : b ≠ u) :
    P.loss {b,a,u} = P.loss {a,u} + P.z b - P.rebate a b := by
  rw [(au.tree_pair l).attach_loss l ev (mem_insert_self _ _) ba (by simp [ba.ne,bu]),
    fee,P.rebate_symm b a,add_sub_assoc]

theorem Laws.second_loss (l : P.Laws) (ev : P.EvenExchange) (ba : P.Adj b a)
    (au : P.Adj a u) (uv : P.Adj u v) (bu : b ≠ u) (bv : b ≠ v) (_av : a ≠ v) :
    P.loss {b,a,u,v} = P.loss {a,u,v} + P.z b - P.rebate a b := by
  have t := (uv.tree_pair l).attach l (mem_insert_self _ _) au
  have out : b ∉ ({a,u,v} : Finset _) := by simp [ba.ne,bu,bv]
  rw [t.attach_loss l ev (mem_insert_self _ _) ba out,fee,P.rebate_symm b a,add_sub_assoc]

theorem Tree.join_tip (t : P.Tree U) (l : P.Laws) (ev : P.EvenExchange)
    (uv : P.Adj u v) (hu : u ∈ U) (xu : P.Adj x u) (out : x ∉ U) (xv : x ≠ v) :
    P.loss (insert x U) = P.loss U + P.loss {x,u,v} - P.loss {u,v} := by
  rw [t.attach_loss l ev hu xu out,
    (uv.tree_pair l).attach_loss l ev (mem_insert_self _ _) xu (by simp [xu.ne,xv])]
  ring

end TriangleFree.Forest.Model
