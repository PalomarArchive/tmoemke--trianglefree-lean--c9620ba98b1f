-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchPair
public import TriangleFree.BranchExchange

@[expose] public section

/-! Track edge multiplicities when the terminal k is exchanged against i,j.
In the first outcome the edges at i,j are unchanged. In the split outcome
neither new pair can use its chord, and the two words share no edge at k. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type}
    {i j k : Fin n} {U : Finset (Fin n)} {x y : Word m × β}
    (P : Model G β)

private theorem absent_at {X : Word m} {t : Fin m}
    (zero : G.degree X i ≤ 0) (ht : G.incidence i t = 1) : X t = false := by
  by_contra ht'
  have hn := G.degree_nonneg_page (put X t false) i
  rw [degree_put,ht,Bool.eq_true_of_not_eq_false ht'] at hn
  simp [bit] at hn
  linarith

theorem split_outer (ev : P.EvenExchange)
    (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) (ki : k ≠ i) (kj : k ≠ j)
    (hx : P.Valid (holes U i j) x) (hy : P.Valid (del (U.erase k)) y) :
    (∃ a b, P.Valid (holes (U.erase k) i j) a ∧ P.Valid (del U) b ∧
      P.pay x + P.pay y ≤ P.pay a + P.pay b ∧
      ∀ t, (G.incidence i t = 1 ∨ G.incidence j t = 1) → a.1 t = x.1 t) ∨
    (∃ a b, P.Valid (holes U i k) a ∧ P.Valid (holes U j k) b ∧
      P.pay x + P.pay y ≤ P.pay a + P.pay b ∧ Missing G a.1 i k ∧ Missing G b.1 j k ∧
      ∀ t, G.incidence k t = 1 → bit (a.1 t) + bit (b.1 t) ≤ 1) := by
  have iy : del (U.erase k) i = 2 := by simp [del,hi,ki.symm]
  have jy : del (U.erase k) j = 2 := by simp [del,hj,kj.symm]
  rcases P.exchange_outer ev hi hj hk ki kj hx hy with ⟨a,b,ha,hb,wt,_,keep⟩ | alt
  · left
    refine ⟨a,b,ha,hb,wt,?_⟩
    intro t ht
    have same : ∀ v ∈ U, del (U.erase k) v = 2 → G.incidence v t = 1 → a.1 t = x.1 t := by
      intro v hv dy hit
      have eq := keep t v hit (.inr dy)
      rw [absent_at (P.deleted hy dy) hit,
        absent_at (P.deleted hb (by simp [del,hv])) hit] at eq
      cases ha' : a.1 t <;> cases hx' : x.1 t <;> norm_num [bit,ha',hx'] at eq <;> rfl
    exact ht.elim (same i hi iy) (same j hj jy)
  right
  have out : P.Output x y (holes U i j) (del (U.erase k)) (holes U i k) (holes U j k) := by
    rcases alt with out | ⟨a,b,ha,hb,wt,no,keep⟩
    · exact out
    exact ⟨b,a,hb,ha,by rwa [add_comm (P.pay b)],fun t xt yt => (no t xt yt).symm,
      fun t v hit d => (add_comm _ _).trans (keep t v hit d)⟩
  obtain ⟨a,b,ha,hb,wt,no,keep⟩ := out
  have kx : holes U i j k = 2 := by norm_num [holes,del,slot,hk,ki,kj]
  have zero := P.deleted hx kx
  refine ⟨a,b,ha,hb,wt,?_,?_,?_⟩
  · exact fun t ht => (no t (ht.symm.absent zero) (ht.absent (P.deleted hy iy))).1
  · exact fun t ht => (no t (ht.symm.absent zero) (ht.absent (P.deleted hy jy))).2
  · intro t hit
    rw [keep t k hit (.inl kx),absent_at zero hit]
    cases y.1 t <;> norm_num [bit]

end TriangleFree.Forest.Model
