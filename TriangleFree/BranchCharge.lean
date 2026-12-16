-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchPair
public import TriangleFree.BranchTree

@[expose] public section

/-! For a missing edge to a leaf, only the parent can incur a page charge.
Two words disjoint at the leaf cannot both charge the same page. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k p : Fin n} {U : Finset (Fin n)} {e : Fin m}
    {x a b : Word m × β}

theorem Tip.classify (t : P.Tip U k p e) (hi : i ∈ U) (hx : P.Valid (holes U i k) x)
    (m : Missing G x.1 i k) : P.GoodPair x i k ∨ (i = p ∧ ∃ K, P.Hit x e K) := by
  by_cases adj : P.Adj i k
  · have eq := t.only i hi adj.symm
    subst i
    by_cases hit : ∃ K, P.Hit x e K
    · exact .inr ⟨rfl,hit⟩
    refine .inl ⟨?_,fun _ _ _ _ _ g _ _ hg _ _ _ => m g hg⟩
    intro f hf _
    have fe := hf.unique t.link.symm
    subst f
    refine ⟨m e hf,?_⟩
    intro K hk sel
    obtain ⟨v,u,d,_,_,eq,_⟩ := hf.at_put K (hx.1 K hk) sel
    exact hit ⟨K,hk,by simp [eq],sel⟩
  exact .inl (GoodPair.of_missing m adj)

theorem Tip.combine (t : P.Tip U k p e) (l : P.Laws) (hi : i ∈ U) (hj : j ∈ U)
    (safe : ∀ v ∈ U, P.SafeBound U v k) (hit : P.HitBound U p k)
    (ha : P.Valid (holes U i k) a) (hb : P.Valid (holes U j k) b)
    (ma : Missing G a.1 i k) (mb : Missing G b.1 j k)
    (disj : ∀ s, G.incidence k s = 1 → bit (a.1 s) + bit (b.1 s) ≤ 1) :
    P.extra U a i k + P.extra U b j k ≤ P.q e := by
  have bound : ∀ {v} {x : Word m × β}, v ∈ U → P.Valid (holes U v k) x →
      Missing G x.1 v k → P.extra U x v k ≤ 0 ∨
      ∃ K, P.Hit x e K ∧ P.extra U x v k ≤ P.gain K := by
    intro v x hv hx miss
    rcases t.classify hv hx miss with g | ⟨rfl,K,h⟩
    · exact .inl (safe v hv x hx g)
    exact .inr ⟨K,h,hit x hx e t.link.symm t.good (miss e t.link.symm) K h⟩
  rcases bound hi ha ma with la | ⟨K,⟨hk,ek,ka⟩,la⟩ <;>
    rcases bound hj hb mb with lb | ⟨L,⟨hl,el,lb'⟩,lb⟩
  · linarith [t.good.1]
  · linarith [t.good.2 L hl el]
  · linarith [t.good.2 K hk ek]
  have ne : K ≠ L := by
    rintro rfl
    obtain ⟨v,f,g,hf,hg,hval,af,_⟩ := t.link.at_put K (ha.1 K hk) ka
    have bf := lb' f (by simp [hval])
    rw [put_of_ne (hf.apart t.link hg.ne.symm)] at bf
    specialize disj f (by simp [hf.incidence])
    norm_num [af,bf,bit] at disj
  exact (add_le_add la lb).trans (l.sharedBound hk hl ne ek el)

end TriangleFree.Forest.Model
