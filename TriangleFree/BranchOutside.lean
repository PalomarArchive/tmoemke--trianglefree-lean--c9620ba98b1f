-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchPrice
public import TriangleFree.BranchTransfer
public import TriangleFree.BranchSplit

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y a b : Word m × β} {K : G.Page} {d : ℚ}

/-- The induction hypothesis covers only proper subtrees. -/
structure Pruning (P : Model G β) (U : Finset (Fin n)) : Prop where
  laws : P.Laws
  even : P.EvenExchange
  tree : P.Tree U
  prior : ∀ V ⊂ U, P.Tree V → P.Settled V

theorem Pruning.safe (s : P.Pruning U) (t : P.Tip U k p e) (hi : i ∈ U) :
    P.SafeBound U i k := by
  intro x hx g
  rw [holes_symm] at hx
  have le := t.safe s.laws s.tree hi (s.prior _ (erase_ssubset t.mem) (s.tree.prune t)) hx g.symm
  rw [extra_symm,extra]
  linarith only [le,t.price s.laws s.even s.tree s.prior]

/-- Exchange a putative counterexample against an optimum with the leaf
restored. Keeping the terminals together would contradict induction. -/
theorem Pruning.outside (s : P.Pruning U) (t : P.Tip U k p e) (hi : i ∈ U) (hj : j ∈ U)
    (ki : k ≠ i) (kj : k ≠ j) (hx : P.Valid (holes U i j) x)
    (c : P.Charge x i j d) (bad : d < P.extra U x i j) :
    ∃ a b, P.Valid (holes U i k) a ∧ P.Valid (holes U j k) b ∧
      Missing G a.1 i k ∧ Missing G b.1 j k ∧
      (∀ u, G.incidence k u = 1 → bit (a.1 u) + bit (b.1 u) ≤ 1) ∧
      P.extra U x i j + P.q e ≤ P.extra U a i k + P.extra U b j k := by
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le (U.erase k))
  rcases P.split_outer s.even hi hj t.mem ki kj hx hy with
     ⟨a,b,ha,hb,pay,same⟩|⟨a,b,ha,hb,pay,ma,mb,disj⟩
  · have prior := s.prior _ (erase_ssubset t.mem) (s.tree.prune t)
    have le := prior.bound (mem_erase.mpr ⟨ki.symm,hi⟩) (mem_erase.mpr ⟨kj.symm,hj⟩)
      ha (c.copy hx ha same)
    unfold extra at le bad
    exact (by linarith only [py,pay,P.pay_le hb,le,bad] : False).elim
  · refine ⟨a,b,ha,hb,ma,mb,disj,?_⟩
    unfold extra
    linarith only [py,pay,t.detour s.laws s.tree hi hj ki kj,
      t.price s.laws s.even s.tree s.prior]

end TriangleFree.Forest.Model
