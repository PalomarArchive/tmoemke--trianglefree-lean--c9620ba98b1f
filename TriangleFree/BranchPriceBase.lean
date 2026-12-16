-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BranchTree
public import TriangleFree.BranchExchange

@[expose] public section

/-! A strict bound for split outputs forces the deletion identity.
At most one of the outputs can use the chord, since its multiplicity
is preserved at the deleted endpoint. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type}
    {P : Model G β} {i j p q : Fin n} {U : Finset (Fin n)} {e f : Fin m}
    {x y u v : Word m × β} {r s : Vec n}

theorem missing_either (hx : P.Valid r x) (hi : r i = 2)
    (keep : ∀ t k, G.incidence k t = 1 → (r k = 2 ∨ s k = 2) →
      bit (u.1 t) + bit (v.1 t) = bit (x.1 t) + bit (y.1 t)) :
    Missing G u.1 i j ∨ Missing G v.1 i j := by
  by_cases hu : Missing G u.1 i j
  · exact .inl hu
  right
  unfold Missing at hu
  push Not at hu
  obtain ⟨t,ht,ut⟩ := hu
  intro g hg
  obtain rfl := ht.unique hg
  have eq := keep t i (by simp [ht.incidence]) (.inl hi)
  have xt := ht.absent (P.deleted hx hi)
  by_contra vt
  rw [Bool.eq_true_of_not_eq_false ut,Bool.eq_true_of_not_eq_false vt,xt] at eq
  cases ey : y.1 t <;> norm_num [bit,ey] at eq

variable [Fintype β]

theorem price_balance (hex : P.Exchange) (ev : P.EvenExchange)
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (split : ∀ u v, P.Valid (holes U i j) u → P.Valid (holes U i j) v →
      (Missing G u.1 i j ∨ Missing G v.1 i j) →
      P.pay u + P.pay v < P.opt (del (U.erase i)) + P.opt (del (U.erase j))) :
    P.opt (del (U.erase i)) + P.opt (del (U.erase j)) =
      P.opt (del U) + P.opt (del ((U.erase i).erase j)) := by
  apply le_antisymm
  · have j' : j ∈ U.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
    have i' : i ∈ U.erase j := mem_erase.mpr ⟨ne,hi⟩
    have ins : insert i ((U.erase i).erase j) = U.erase j := by
      rw [erase_right_comm,insert_erase i']
    have pair : del ((U.erase i).erase j) + slot i + slot j = holes U i j := by
      rw [holes,erase_slots j',erase_slots hi]
      funext k
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le (U.erase j))
    obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le (U.erase i))
    have out := hex.two (s := (U.erase i).erase j) (by simp) (by simp) ne
      (x := x) (y := y) (by rwa [ins]) (by rwa [insert_erase j'])
    rw [ins,insert_erase j',insert_erase hi,pair] at out
    rcases out with ⟨u,v,hu,hv,wt,_⟩ | ⟨u,v,hu,hv,wt,_,keep⟩
    · linarith [P.pay_le hu,P.pay_le hv]
    · have h := split u v hu hv (missing_either hx (by simp [del,i']) keep)
      linarith
  · obtain ⟨x,hx,px⟩ := P.opt_exists _ (del_le U)
    obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le ((U.erase i).erase j))
    rcases P.exchange_inner ev hi hj ne hx hy with
        ⟨u,v,hu,hv,wt,_⟩ | ⟨u,v,hu,hv,wt,_,keep⟩
    · linarith [P.pay_le hu,P.pay_le hv]
    · have h := split u v hu hv (missing_either hx (by simp [del,hi]) keep)
      linarith

theorem Tip.restrict (a : P.Tip U i p e) (ij : i ≠ j) (pj : p ≠ j) :
    P.Tip (U.erase j) i p e :=
  ⟨mem_erase.mpr ⟨ij,a.mem⟩,mem_erase.mpr ⟨pj,a.parent⟩,a.link,a.good,
    fun k hk => a.only k (mem_of_mem_erase hk)⟩

theorem Tip.price_small (a : P.Tip U i p e) (small : U.card ≤ 2) :
    P.opt (del (U.erase i)) = P.opt (del U) + P.fee i p := by
  have sub : ({i,p} : Finset _) ⊆ U := insert_subset_iff.mpr ⟨a.mem,singleton_subset_iff.mpr a.parent⟩
  have eq := eq_of_subset_of_card_le sub (by simpa [a.link.ne] using small)
  have ne := a.link.ne
  rw [← eq,erase_insert (by simpa)]
  unfold fee rebate z loss
  ring

end TriangleFree.Forest.Model
