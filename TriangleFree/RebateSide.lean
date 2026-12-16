-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RebateTip

@[expose] public section

/-! Removing an outward leaf preserves its pair loss to every other
vertex when the parent replaces the leaf. The two sides of a doubly
marked edge can thus be distinguished by the loss to one endpoint. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k p i : Fin n} {U : Finset (Fin n)} {e : Fin m}

theorem Tip.same_rho (t : P.Tip U k p e) (l : P.Laws) (tree : P.Tree U)
    (par : P.Parent k p) (hi : i ∈ U) (ki : k ≠ i) : P.rho k i = P.rho p i := by
  rw [t.shift l tree hi ki,fee,P.rebate_symm k p,(l.prices par t.link.symm).2.2.2.1]
  ring

theorem Tree.sides (tree : P.Tree U) (l : P.Laws) (ab : P.Mark a b) (ba : P.Mark b a)
    (ha : a ∈ U) (hb : b ∈ U) (hi : i ∈ U) :
    (P.rho a i = P.z a ∧ (i = a ∨ P.z a < P.z i)) ∨
    (P.rho a i = P.rho a b ∧ P.z b ≤ P.z i) := by
  induction U using Finset.strongInductionOn generalizing i with
  | _ U ih =>
    by_cases ia : i = a
    · subst i
      exact .inl ⟨P.rho_self a,.inl rfl⟩
    by_cases ib : i = b
    · subst i
      exact .inr ⟨rfl,le_rfl⟩
    have big : 2 < U.card := by
      have sub : ({i,a,b} : Finset _) ⊆ U :=
        insert_subset_iff.mpr ⟨hi,insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩⟩
      have bound := card_le_card sub
      simp [ia,ib,ab.1.ne] at bound
      omega
    obtain ⟨k,p,e,t,ka,kb⟩ := tree.off_center l ab.1 ha hb big
    have prior (i : Fin n) := ih _ (erase_ssubset t.mem) (i := i) (tree.prune t)
      (mem_erase.mpr ⟨ka.symm,ha⟩) (mem_erase.mpr ⟨kb.symm,hb⟩)
    by_cases ik : i = k
    · subst i
      have par := t.outward l tree ab ba ha hb ka kb
      have up := l.increase par
      rw [P.rho_symm a k,t.same_rho l tree par ha ka,P.rho_symm p a]
      rcases prior (i := p) (mem_erase.mpr ⟨t.link.ne.symm,t.parent⟩) with
        ⟨eq,rfl|lt⟩|⟨eq,le⟩
      · exact .inl ⟨eq,.inr up⟩
      · exact .inl ⟨eq,.inr (lt.trans up)⟩
      · exact .inr ⟨eq,le.trans up.le⟩
    exact prior (i := i) (mem_erase.mpr ⟨ik,hi⟩)

end TriangleFree.Forest.Model
