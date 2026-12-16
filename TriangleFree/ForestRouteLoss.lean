-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForestRouteBounds

@[expose] public section

/-! Exact path deletion and reservation identities. Each of the two
proper paths loses at most the price of its outermost edge after
subtracting its weight. Those two edges have strictly positive q. -/
namespace TriangleFree.Forest.Model
open Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {i j k v : Fin n} {U : Finset (Fin n)} {W B L : ℚ}

theorem Route.exact_loss (p : P.Route i k U W B L) (l : P.Laws) :
    P.loss U = (∑ v ∈ U, P.z v) - B ∧ P.rho i k = P.loss U - W ∧ P.rho i k = L := by
  induction U using Finset.strongInductionOn generalizing i k W B L with
  | _ U ih =>
    apply p.eq_of_upper l
    cases p with
    | point => simp [z]
    | @step i j k U W B L e h ht hi t =>
      have rt := t.reverse l
      cases rt with
      | point =>
        rw [Finset.sum_insert hi, Finset.sum_singleton]
        unfold rebate
        linarith
      | @step k v j U W B L f g gt hk body =>
        have hik : i ≠ k := fun he => hi (he.symm ▸ Finset.mem_insert_self _ _)
        have hi' : i ∉ U := fun hm => hi (Finset.mem_insert_of_mem hm)
        have small₁ : insert k U ⊂ insert i (insert k U) := Finset.ssubset_insert hi
        have small₂ : insert i U ⊂ insert i (insert k U) := by
          rw [Finset.insert_comm i k]
          exact Finset.ssubset_insert (by simp [hik.symm,hk])
        have small₃ : U ⊂ insert i (insert k U) := (Finset.ssubset_insert hk).trans small₁
        have head := Route.step h ht hi' (body.reverse l)
        have back := Route.step g gt hk body
        have full := Route.step h ht hi t
        obtain ⟨hl,ha,hb⟩ := ih _ small₂ head
        obtain ⟨gl,ga,gb⟩ := ih _ small₁ back
        have sub := (ih _ small₃ body).1
        have gap : P.loss (insert i U) + P.loss (insert k U) <
            2 * (P.w e + (P.w f + W)) := by
          have a := min_le_left (P.rho i j) L
          have b := min_le_left (P.rho k v) L
          linarith [P.weight_gap h ht, P.weight_gap g gt]
        have hloss := full.exchange_bound l.exchange hi' hk hik ⟨_,body.first⟩ gap
        rw [Finset.sum_insert hi'] at hl
        rw [Finset.sum_insert hi]
        linarith

end TriangleFree.Forest.Model
