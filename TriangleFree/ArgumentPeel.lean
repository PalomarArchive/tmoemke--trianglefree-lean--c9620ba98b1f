-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ArgumentPairs
public import TriangleFree.ArgumentSplit
public import TriangleFree.ArgumentEven

@[expose] public section

/-! Pair the occurrences of all selected arguments. Each exchange compares
to a fresh optimum with every hub deleted. The selected mask of omitted
edges stays absent throughout, even when tips have repeated locations. -/
namespace TriangleFree.Forest.Model
open Finset Graph
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {ι : Type} [DecidableEq ι] {f : ι → Fin n} {A : Finset ι}
    {T : Finset (Fin n)} {F : Finset (Fin m)} {x : Word m × β} {P : Model G β}

theorem argument_pairs (ev : P.EvenExchange) (fit : FitsTree T f A)
    (even : Even A.card) (hx : P.Valid (demand T f A) x) (touch : Meets G T F) (empty : Blank F x.1) :
    ∃ (C : Finset (ι × ι)) (z : ι × ι → Word m × β), Pairing A C ∧
      (∀ q ∈ C, P.Valid (demand T f {q.1,q.2}) (z q) ∧ Blank F (z q).1) ∧
      P.pay x - P.opt (del T) ≤ ∑ q ∈ C, (P.pay (z q) - P.opt (del T)) := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp [demand] at hx
      exact ⟨∅,fun _ => x,.empty,by simp,by simpa using sub_nonpos.mpr (P.pay_le hx)⟩
    obtain ⟨y,hy,py⟩ := P.opt_exists _ (del_le T)
    obtain ⟨j,hj,ne,u,v,hu,hv,pay,keep,_⟩ := P.take_two ev hi (fit.pairable even) hx hy
    obtain ⟨bu,bv⟩ := empty.both (blank_deleted hy touch) keep
    let B := (A.erase i).erase j
    have hj' := mem_erase.mpr ⟨ne,hj⟩
    have sub : B ⊂ A := Finset.ssubset_of_ssubset_of_subset (erase_ssubset hj') (erase_subset _ _)
    have evenB : Even B.card := by
      have card : A.card = B.card + 2 := by
        have eq := card_erase_add_one hi
        have eq' := card_erase_add_one hj'
        unfold B
        omega
      rw [card,Nat.even_add] at even
      exact even.mpr ⟨1,rfl⟩
    obtain ⟨C,z,pairs,valid,le⟩ := ih B sub (FitsTree.sub T f fit sub.1) evenB hu bu
    have out : i ∉ B := by simp [B]
    have fresh : (i,j) ∉ C := fun h => out (pairs.ends h).1
    let w := Function.update z (i,j) v
    have vw : w (i,j) = v := by simp [w]
    have old (q) (hq : q ∈ C) : w q = z q :=
      Function.update_of_ne (show q ≠ (i,j) from fun eq => fresh (eq ▸ hq)) _ _
    refine ⟨insert (i,j) C,w,?_,?_,?_⟩
    · have h := pairs.more ne.symm out (show j ∉ B by simp [B])
      rwa [show insert j B = A.erase i from insert_erase hj',insert_erase hi] at h
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · rw [vw]
        exact ⟨hv,bv⟩
      · rw [old q hq]
        exact valid q hq
    · rw [sum_insert fresh,vw,sum_congr (rfl : C = C)
        (show ∀ q ∈ C, P.pay (w q) - P.opt (del T) = P.pay (z q) - P.opt (del T)
          from fun q hq => by rw [old q hq])]
      linarith only [pay,py,le]

end TriangleFree.Forest.Model
