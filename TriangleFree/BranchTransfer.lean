-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchPair

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y a b : Word m × β} {K : G.Page} {d : ℚ}

/-- A charge is zero in the safe case. Otherwise it comes with an actual
prescribed triangle completed at the released endpoints. -/
def Charge (P : Model G β) (x : Word m × β) (i j : Fin n) (d : ℚ) : Prop :=
  (P.GoodPair x i j ∧ d = 0) ∨ ∃ e K, G.Links e i j ∧ P.Eligible e ∧ x.1 e = false ∧
    P.Hit x e K ∧ d = P.gain K

theorem Charge.nonneg (c : P.Charge x i j d) (l : P.Laws) : 0 ≤ d := by
  rcases c with ⟨_,rfl⟩|⟨_,K,_,_,_,hit,rfl⟩
  · exact le_rfl
  · exact (l.pages K hit.1).le

theorem Charge.symm (c : P.Charge x i j d) : P.Charge x j i d := by
  rcases c with ⟨g,rfl⟩|⟨e,K,h,t,m,hit,rfl⟩
  · exact .inl ⟨g.symm,rfl⟩
  · exact .inr ⟨e,K,h.symm,t,m,hit,rfl⟩

omit [Fintype β] in
theorem hit_copy {r : Vec n} (hx : P.Valid r x) (h : G.Links e i j)
    (hk : K ∈ P.T) (sel : ∀ t ∈ K.val, put x.1 e true t = true)
    (same : ∀ t, (G.incidence i t = 1 ∨ G.incidence j t = 1) → a.1 t = x.1 t) :
    ∀ t ∈ K.val, put a.1 e true t = true := by
  obtain ⟨v,f,g,hf,hg,eq,_⟩ := h.at_put K (hx.1 K hk) sel
  intro t ht
  specialize sel t ht
  have st : a.1 t = x.1 t := by
    apply same
    simp only [eq,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact .inl (by simp [h.incidence])
    · exact .inl (by simp [hf.incidence])
    · exact .inr (by simp [hg.incidence])
  by_cases ne : t = e
  · subst t
    simp [put]
  rw [put_of_ne ne,st]
  rwa [put_of_ne ne] at sel

theorem Charge.copy {r s : Vec n} (c : P.Charge x i j d) (hx : P.Valid r x) (ha : P.Valid s a)
    (same : ∀ t, (G.incidence i t = 1 ∨ G.incidence j t = 1) → a.1 t = x.1 t) :
    P.Charge a i j d := by
  have keep (e : Fin m) (h : G.Links e i j) := same e (.inl (by simp [h.incidence]))
  rcases c with ⟨g,rfl⟩|⟨e,K,h,t,m,hit,rfl⟩
  · left
    refine ⟨⟨?_,fun u v w e f t he hf ht K hk eq =>
      (keep t ht).trans (g.2 u v w e f t he hf ht K hk eq)⟩,rfl⟩
    intro e h good
    obtain ⟨m,safe⟩ := g.1 e h good
    exact ⟨(keep e h).trans m,fun K hk sel =>
      safe K hk (hit_copy ha h hk sel (fun t ht => (same t ht).symm))⟩
  · exact .inr ⟨e,K,h,t,(keep e h).trans m,⟨hit.1,hit.2.1,hit_copy hx h hit.1 hit.2.2 same⟩,rfl⟩

theorem Settled.bound (s : P.Settled U) (hi : i ∈ U) (hj : j ∈ U)
    (hx : P.Valid (holes U i j) x) (c : P.Charge x i j d) : P.extra U x i j ≤ d := by
  rcases c with ⟨g,rfl⟩|⟨e,K,h,t,m,hit,rfl⟩
  · exact s.safe i hi j hj x hx g
  · exact s.hit i hi j hj x hx e h t m K hit

end TriangleFree.Forest.Model
