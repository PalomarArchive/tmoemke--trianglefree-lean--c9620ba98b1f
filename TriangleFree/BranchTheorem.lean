-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchMaximum
public import TriangleFree.BranchPriceSum

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y a b : Word m × β} {K : G.Page} {d : ℚ}

theorem Pruning.terminal (s : P.Pruning U) (t : P.Tip U j p e) (hi : i ∈ U)
    (hx : P.Valid (holes U i j) x) (c : P.Charge x i j d) : P.extra U x i j ≤ d := by
  rcases c with ⟨g,rfl⟩|⟨f,K,h,u,m,hit,rfl⟩
  · exact s.safe t hi x hx g
  · have eq := t.only i hi ⟨f,h.symm,u⟩
    subst i
    exact s.hit t x hx f h u m K hit

theorem Pruning.bound (s : P.Pruning U) (t : P.Tip U k p e) (hi : i ∈ U) (hj : j ∈ U)
    (hx : P.Valid (holes U i j) x) (c : P.Charge x i j d) : P.extra U x i j ≤ d := by
  by_cases ki : k = i
  · subst k
    rw [extra_symm]
    rw [holes_symm] at hx
    exact s.terminal t hj hx c.symm
  by_cases kj : k = j
  · subst k
    exact s.terminal t hi hx c
  by_contra! bad
  obtain ⟨a,b,ha,hb,ma,mb,disj,gap⟩ := s.outside t hi hj ki kj hx c bad
  have sum := t.combine s.laws hi hj (fun _ hv => s.safe t hv) (s.hit t) ha hb ma mb disj
  linarith only [bad,gap,sum,c.nonneg s.laws]

theorem Tree.settled (t : P.Tree U) (l : P.Laws) (ev : P.EvenExchange) : P.Settled U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases big : 1 < U.card
    · obtain ⟨k,p,e,a⟩ := t.tip l big
      have s : P.Pruning U := ⟨l,ev,t,ih⟩
      exact ⟨fun _ _ _ u => u.price l ev t ih,
        fun _ hi _ hj _ hx g => s.bound a hi hj hx (.inl ⟨g,rfl⟩),
        fun _ hi _ hj _ hx f h u m K hit => s.bound a hi hj hx (.inr ⟨f,K,h,u,m,hit,rfl⟩)⟩
    · exact t.small l (le_of_not_gt big)

/-- The three simultaneous subtree conclusions. The eligible edges are
counted once each, in their stored orientation. No degree bound on U or
strict separation of prices is needed. -/
def SubtreeBound (P : Model G β) (U : Finset (Fin n)) : Prop :=
  P.loss U = (∑ i ∈ U, P.z i) -
    (∑ e ∈ P.treeEdges U, P.rebate (G.edge e).1 (G.edge e).2) ∧
  ∀ i ∈ U, ∀ j ∈ U, P.SafeBound U i j ∧ P.HitBound U i j

theorem Tree.subtree (t : P.Tree U) (l : P.Laws) (ev : P.EvenExchange) :
    P.SubtreeBound U := by
  have s := t.settled l ev
  exact ⟨t.loss_of_settled l (fun _ v => v.settled l ev),
    fun i hi j hj => ⟨s.safe i hi j hj,s.hit i hi j hj⟩⟩

end TriangleFree.Forest.Model
