-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustRoot

@[expose] public section

/-! Move an endpoint through a leaf without changing the excess.
For an exterior leaf keep the full detour term in the split inequality. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k p : Fin n} {U : Finset (Fin n)} {e : Fin m}
    {x : Word m × β}

theorem Tip.move_extra (t : P.Tip U k p e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (hj : j ∈ U) (ne : k ≠ j)
    (hx : P.Valid (holes U k j) x) (g : P.GoodPair x k j) :
    ∃ y, P.Valid (holes (U.erase k) p j) y ∧ P.GoodPair y p j ∧
      P.extra U x k j = P.extra (U.erase k) y p j := by
  obtain ⟨hy,pay,safe⟩ := t.safe_insert hx g ne
  refine ⟨_,hy,safe,?_⟩
  unfold extra
  linarith only [pay,(tree.settled l ev).price _ _ _ t,t.shift l tree hj ne]

theorem Tip.rebate_split (t : P.Tip U k p e) (l : P.Laws) (ev : P.EvenExchange)
    (tree : P.Tree U) (hi : i ∈ U) (hj : j ∈ U) (ki : k ≠ i) (kj : k ≠ j)
    (hx : P.Valid (holes U i j) x) (g : P.GoodPair x i j) (r : ℚ)
    (bad : -r < P.extra U x i j)
    (ih : ∀ y, P.Valid (holes (U.erase k) i j) y → P.GoodPair y i j →
      P.extra (U.erase k) y i j ≤ -r) :
    ∃ a b, P.Valid (holes U i k) a ∧ P.Valid (holes U j k) b ∧
      Missing G a.1 i k ∧ Missing G b.1 j k ∧
      (∀ s, G.incidence k s = 1 → bit (a.1 s) + bit (b.1 s) ≤ 1) ∧
      P.extra U x i j + P.q e + (P.z p + P.rho i j - P.rho i p - P.rho j p) ≤
        P.extra U a i k + P.extra U b j k := by
  obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le (U.erase k))
  rcases P.split_outer ev hi hj t.mem ki kj hx hy with
      ⟨a,b,ha,hb,pay,same⟩|⟨a,b,ha,hb,pay,ma,mb,disj⟩
  · have c : P.Charge x i j 0 := .inl ⟨g,rfl⟩
    have ga : P.GoodPair a i j := by
      rcases c.copy hx ha same with ⟨safe,_⟩|⟨_,K,_,_,_,hit,eq⟩
      · exact safe
      · exact ((l.pages K hit.1).ne eq).elim
    have le := ih a ha ga
    unfold extra at le bad
    exact (by linarith only [py,pay,P.pay_le hb,le,bad] : False).elim
  · refine ⟨a,b,ha,hb,ma,mb,disj,?_⟩
    unfold extra
    rw [P.rho_symm i k,P.rho_symm j k,t.shift l tree hi ki,t.shift l tree hj kj,
      P.rho_symm i p,P.rho_symm j p,t.cost]
    linarith only [py,pay,(tree.settled l ev).price _ _ _ t]

end TriangleFree.Forest.Model
