-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchPriceBase
public import TriangleFree.BranchChord
public import TriangleFree.BranchSafe
public import TriangleFree.BranchPair

@[expose] public section

/-! Deleting a tip costs its fee. In each split output one solution
avoids the chord, so the pair can incur at most one extra charge.
The positive q-value of the opposite tip makes the bound strict. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i p : Fin n} {U : Finset (Fin n)} {e : Fin m}

theorem Tip.price (a : P.Tip U i p e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (ih : ∀ V ⊂ U, P.Tree V → P.Settled V) :
    P.opt (del (U.erase i)) = P.opt (del U) + P.fee i p := by
  by_cases big : 2 < U.card
  · obtain ⟨j,q,f,ji,b⟩ := tree.other l a
    have pj := a.parent_ne tree b ji.symm big
    have qi := b.parent_ne tree a ji big
    have si := ih _ (erase_ssubset a.mem) (tree.prune a)
    have sj := ih _ (erase_ssubset b.mem) (tree.prune b)
    have pi' := sj.price _ _ _ (a.restrict ji.symm pj)
    have pj' := si.price _ _ _ (b.restrict ji qi)
    rw [erase_right_comm] at pi'
    have no : ¬ P.Adj i j := fun h => pj (a.only j b.mem h).symm
    have low (x : Word m × β) (hx : P.Valid (holes U i j) x) (m : Missing G x.1 i j) :=
      a.safe l tree b.mem si hx (GoodPair.of_missing m no)
    have high (x : Word m × β) (hx : P.Valid (holes U i j) x) :=
      a.chord l tree b.mem ji.symm pj si hx
    have gap := a.gap b l tree ji.symm pj
    have eq := price_balance l.exchange ev a.mem b.mem ji.symm (by
      intro u v hu hv miss
      rcases miss with mu|mv
      · linarith only [pi',pj',gap,b.good.1,low u hu mu,high v hv]
      · linarith only [pi',pj',gap,b.good.1,low v hv mv,high u hu])
    linarith only [eq,pi']
  · exact a.price_small (le_of_not_gt big)

end TriangleFree.Forest.Model
