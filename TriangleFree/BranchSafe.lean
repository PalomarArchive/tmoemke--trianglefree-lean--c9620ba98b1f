-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchSafeBase
public import TriangleFree.BranchMetric

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j p : Fin n} {U : Finset (Fin n)} {x : Word m × β} {e : Fin m}


/-- Inserting the leaf edge preserves safety for the two remaining slots.
A page newly blocked at the parent would already have had a selected chord. -/
theorem Tip.safe_insert (a : P.Tip U i p e) (hx : P.Valid (holes U i j) x)
    (g : P.GoodPair x i j) (ne : i ≠ j) :
    P.Valid (holes (U.erase i) p j) (put x.1 e true, x.2) ∧
    P.pay (put x.1 e true, x.2) = P.pay x + P.w e ∧
    P.GoodPair (put x.1 e true, x.2) p j := by
  by_cases h : p = j
  · subst j
    obtain ⟨xe,avoid⟩ := g.1 e a.link a.good
    rw [a.reserve p] at hx
    obtain ⟨hy,pay⟩ := P.place a.link hx xe avoid
    exact ⟨hy,pay,fun _ hf => (hf.ne rfl).elim,fun _ _ _ _ _ _ _ _ hf => (hf.ne rfl).elim⟩
  obtain ⟨hy,pay⟩ := a.insert_valid hx h
  have st := Only.starts (a.parent_free hx h) a.link.symm
  refine ⟨hy,pay,?_,fun _ _ _ _ _ _ _ _ ht _ _ _ => st.absent ht ne.symm⟩
  intro f hf elig
  refine ⟨st.absent hf ne.symm, ?_⟩
  intro K hk sel
  obtain ⟨v,u,t,hu,ht,eq,xu,xt⟩ := hf.at_put K (hy.1 K hk) sel
  have hv := st _ _ hu xu
  subst v
  have he := hu.unique a.link.symm
  subst u
  have absent := g.2 p ⟨e,a.link,a.good⟩ ⟨f,hf,elig⟩ e f t a.link hf ht.symm K hk
      (eq.trans (Finset.insert_comm _ _ _))
  change put x.1 e true t = true at xt
  rw [put_of_ne (ht.symm.apart a.link (Ne.symm h)), absent] at xt
  cases xt

theorem Tip.safe (a : P.Tip U i p e) (l : P.Laws) (tree : P.Tree U)
    (hj : j ∈ U) (ih : P.Settled (U.erase i)) (hx : P.Valid (holes U i j) x)
    (g : P.GoodPair x i j) :
    P.pay x ≤ P.opt (del (U.erase i)) - P.fee i p + P.rho i j := by
  by_cases ne : i = j
  · subst j
    have eq : del U = del (U.erase i) + (slot i + slot i) := by
      simpa only [insert_erase a.mem] using del_insert_slot (notMem_erase i U)
    simp only [holes,eq,add_sub_cancel_right] at hx
    rw [P.rho_self,fee]
    linarith [P.pay_le hx,P.rebate_nonneg l.exchange l.sharedBound a.link a.good]
  obtain ⟨hy,pay,good⟩ := a.safe_insert hx g ne
  have le := ih.safe p (mem_erase.mpr ⟨a.link.ne.symm,a.parent⟩)
    j (mem_erase.mpr ⟨Ne.symm ne,hj⟩) _ hy good
  unfold extra at le
  rw [a.shift l tree hj ne]
  linarith

end TriangleFree.Forest.Model
