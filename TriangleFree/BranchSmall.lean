-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchPair

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {k p : Fin n} {U : Finset (Fin n)} {e : Fin m}

/-- On two vertices the hit edge fills both slots. Relaxing just the
page completed by that edge suffices for the resulting configuration. -/
theorem Tip.hit_small (a : P.Tip U k p e) (_l : P.Laws) (small : U.card ≤ 2) :
    P.HitBound U p k := by
  have ne := a.link.ne.symm
  have sub : ({p,k} : Finset _) ⊆ U :=
    insert_subset_iff.mpr ⟨a.parent,singleton_subset_iff.mpr a.mem⟩
  have eq := eq_of_subset_of_card_le sub (by simpa [ne] using small)
  have slots : holes U p k = slot p + slot k := by
    rw [holes,← eq,del_insert_slot (by simpa : p ∉ ({k} : Finset _)),del_single]
    funext v
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  intro x hx f hf gf xf K hit
  rw [slots] at hx
  obtain ⟨_,hy⟩ := P.violation hf hx xf hit.1 hit.2.2
  have pay : P.pay (put x.1 f true,x.2) ≤ (P.relax K).opt 0 := (P.relax K).pay_le hy
  rw [P.put_pay xf] at pay
  rw [extra,← eq,P.rho_eq hf gf,loss,gain]
  linarith only [pay]

theorem Tree.small (_tree : P.Tree U) (_l : P.Laws) (small : U.card ≤ 1) :
    P.Settled U := by
  have unique : ∀ {i j : Fin n}, i ∈ U → j ∈ U → i = j := card_le_one_iff.mp small
  constructor
  · intro i p e a
    exact (a.link.ne (unique a.mem a.parent)).elim
  · intro i hi j hj x hx _
    obtain rfl := unique hi hj
    have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa using small)
    rw [holes,← eq,del_single,sub_self] at hx
    rw [extra,← eq,P.rho_self,z,loss]
    linarith only [P.pay_le hx]
  · intro i hi j hj x hx f hf
    exact (hf.ne (unique hi hj)).elim

end TriangleFree.Forest.Model
