-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchMetric
public import TriangleFree.BranchSafeBase

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j p : Fin n} {U : Finset (Fin n)} {x : Word m × β} {e : Fin m}

/-- After inserting the tip edge, every page completed at the parent
uses this same edge. Its eligibility pays for the entire extra loss. -/
theorem Tip.chord (a : P.Tip U i p e) (l : P.Laws) (tree : P.Tree U)
    (hj : j ∈ U) (ij : i ≠ j) (pj : p ≠ j)
    (ih : P.Settled (U.erase i)) (hx : P.Valid (holes U i j) x) :
    P.pay x ≤ P.opt (del (U.erase i)) - P.fee i p + P.rho i j + P.q e := by
  obtain ⟨hy,py⟩ := a.insert_valid hx pj
  have hp := mem_erase.mpr ⟨a.link.ne.symm,a.parent⟩
  have hj' := mem_erase.mpr ⟨ij.symm,hj⟩
  have st := Only.starts (a.parent_free hx pj) a.link.symm
  have miss : ∀ f, G.Links f p j → put x.1 e true f = false := fun _ h => st.absent h ij.symm
  have bound : P.extra (U.erase i) (put x.1 e true, x.2) p j ≤ P.q e := by
    by_contra! high
    apply high.not_ge
    refine le_trans (ih.safe p hp j hj' _ hy ?_) a.good.1.le
    refine ⟨fun f hf gf => ⟨miss f hf,?_⟩,fun _ _ _ _ _ g _ _ hg _ _ _ => miss g hg⟩
    intro K hK full
    obtain ⟨b,r,s,hr,_,hval,yr,_⟩ := hf.at_put K (hy.1 K hK) full
    have bi := st r b hr yr
    subst b
    have he : e ∈ K.val := by rw [hval,a.link.symm.unique hr]; simp
    have hit := ih.hit p hp j hj' _ hy f hf gf (miss f hf) K ⟨hK,by simp [hval],full⟩
    exact high.not_ge (hit.trans (a.good.2 K hK he))
  unfold extra at bound
  linarith only [bound, py, a.shift l tree hj ij]

end TriangleFree.Forest.Model
