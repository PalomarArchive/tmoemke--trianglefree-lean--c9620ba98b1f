-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RebateOutside
public import TriangleFree.RebateRoute

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}

theorem Tree.deduction (tree : P.Tree U) (l : P.Laws) (ev : P.EvenExchange)
    (edge : G.Links d b a) (strong : P.Strong d) (pos : 0 < P.rebate a b)
    (ha : a ∈ U) (hb : b ∈ U) : P.Deduction U a b := by
  obtain ⟨ab,ba⟩ := l.both_marks edge strong pos
  have low := ba.2
  rw [P.rho_symm b a] at low
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro i hi j hj ai aj ij x hx g
    by_cases big : 2 < U.card
    · obtain ⟨k,p,e,t,ka,kb⟩ := tree.off_center l ab.1 ha hb big
      have par := t.outward l tree ab ba ha hb ka kb
      have prior : P.Deduction (U.erase k) a b := ih _ (erase_ssubset t.mem)
        (tree.prune t) (mem_erase.mpr ⟨ka.symm,ha⟩) (mem_erase.mpr ⟨kb.symm,hb⟩)
      by_cases ki : k = i
      · subst i
        have higher : P.z a < P.z k := by
          rcases tree.sides l ab ba ha hb t.mem with ⟨_,eq|gt⟩|⟨eq,_⟩
          · exact (ka eq).elim
          · exact gt
          · exact (low.ne (eq.symm.trans ai)).elim
        have ne : k ≠ j := by rintro rfl; rw [P.rho_self] at ij; exact higher.ne ij.symm
        have ap : P.rho a p = P.z a := by
          rw [P.rho_symm a k,t.same_rho l tree par ha ka,P.rho_symm p a] at ai
          exact ai
        rw [t.same_rho l tree par hj ne] at ij
        exact t.deduct l ev tree hj ne prior ap aj ij hx g
      by_cases kj : k = j
      · subst j
        have ap : P.rho a p = P.z a := by
          rw [P.rho_symm a k,t.same_rho l tree par ha ka,P.rho_symm p a] at aj
          exact aj
        rw [P.rho_symm i k,t.same_rho l tree par hi ki] at ij
        exact t.deduct_right l ev tree hi ki prior ap ai ij hx g
      exact t.exterior l ev tree edge strong pos ha hb kb prior hi hj ki kj ai aj ij hx g
    · have eq := eq_of_subset_of_card_le
        (show ({a,b} : Finset _) ⊆ U from insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩)
        (by simpa [ab.1.ne] using le_of_not_gt big)
      subst U
      have only (v : Fin n) (hv : v ∈ ({a,b} : Finset _)) (av : P.rho a v = P.z a) :
          v = a := by
        rcases mem_insert.mp hv with h|h
        · exact h
        rw [mem_singleton.mp h] at av
        exact (low.ne av).elim
      obtain rfl := only i hi ai
      obtain rfl := only j hj aj
      rw [holes,← erase_slots (mem_insert_self _ _),erase_insert (by simpa using ab.1.ne)] at hx
      rw [extra,P.rho_self,rebate]
      unfold z loss
      linarith only [P.pay_le hx]

theorem Tree.rebate_bound {W B L : ℚ} (tree : P.Tree U) (l : P.Laws) (ev : P.EvenExchange)
    (edge : G.Links d b a) (strong : P.Strong d) (hb : b ∈ U)
    (r : P.Route i j V W B L) (sub : V ⊆ U) (ha : a ∈ V) (out : b ∉ V)
    (hx : P.Valid (holes U i j) x) (g : P.GoodPair x i j) :
    P.extra U x i j ≤ -P.rebate a b := by
  by_cases pos : 0 < P.rebate a b
  · obtain ⟨ab,ba⟩ := l.both_marks edge strong pos
    obtain ⟨ai,aj,ij⟩ := r.through l ab ba ha out
    exact tree.deduction l ev edge strong pos (sub ha) hb i (sub r.first) j (sub r.last)
      ai aj ij x hx g
  exact ((tree.settled l ev).safe i (sub r.first) j (sub r.last) x hx g).trans
    (neg_nonneg.mpr (le_of_not_gt pos))

end TriangleFree.Forest.Model
