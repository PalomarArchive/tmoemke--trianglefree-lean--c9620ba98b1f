-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchOutside
public import TriangleFree.BranchCharge
public import TriangleFree.BranchSmall

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y a b : Word m × β} {K : G.Page} {d : ℚ}

/-- Record only the terminals and the solution when maximizing excess.
The edge and the violated page are witnesses, not part of the objective. -/
def FailedTip (P : Model G β) (U : Finset (Fin n)) (i j : Fin n) (x : Word m × β) : Prop :=
  ∃ e K, P.Tip U j i e ∧ x.1 e = false ∧ P.Valid (holes U i j) x ∧ P.Hit x e K ∧
    P.gain K < P.extra U x i j

theorem Pruning.increase (s : P.Pruning U) (big : 2 < U.card) (fail : P.FailedTip U i j x) :
    ∃ k a, P.FailedTip U i k a ∧ P.extra U x i j < P.extra U a i k := by
  obtain ⟨f,K,t,miss,hx,hit,bad⟩ := fail
  obtain ⟨k,p,e,kj,u⟩ := s.tree.other s.laws t
  have ki := (t.parent_ne s.tree u kj.symm big).symm
  have c : P.Charge x i j (P.gain K) := .inr ⟨f,K,t.link.symm,t.good,miss,hit,rfl⟩
  obtain ⟨a,b,ha,hb,ma,mb,_,gap⟩ := s.outside u t.parent t.mem ki kj hx c bad
  have no : ¬ P.Adj j k := fun h => ki (t.only k u.mem h)
  have low := s.safe u t.mem b hb (GoodPair.of_missing mb no)
  have pos := c.nonneg s.laws
  have step : P.extra U x i j < P.extra U a i k := by linarith only [low,gap,u.good.1]
  rcases u.classify t.parent ha ma with safe|⟨rfl,L,alt⟩
  · have le := s.safe u t.parent a ha safe
    exact (by linarith only [pos,bad,step,le] : False).elim
  · refine ⟨k,a,⟨e,L,u,ma e u.link.symm,ha,alt,?_⟩,step⟩
    linarith only [pos,bad,gap,low,u.good.2 L alt.1 alt.2.1]

theorem Pruning.hit (s : P.Pruning U) (t : P.Tip U k p e) : P.HitBound U p k := by
  classical
  by_cases big : 2 < U.card
  · intro x hx f hf _ miss K hit
    have fe := hf.unique t.link.symm
    subst f
    by_contra! bad
    let W := Fin n × (Word m × β)
    let failures := (univ : Finset W).filter fun z => P.FailedTip U p z.1 z.2
    have ne : failures.Nonempty :=
      ⟨(k,x),mem_filter.mpr ⟨mem_univ _,e,K,t,miss,hx,hit,bad⟩⟩
    obtain ⟨z,hz,maximal⟩ := exists_max_image failures (fun z => P.extra U z.2 p z.1) ne
    obtain ⟨j,a,fail,larger⟩ := s.increase big (mem_filter.mp hz).2
    exact larger.not_ge (maximal (j,a) (mem_filter.mpr ⟨mem_univ _,fail⟩))
  · exact t.hit_small s.laws (le_of_not_gt big)

end TriangleFree.Forest.Model
