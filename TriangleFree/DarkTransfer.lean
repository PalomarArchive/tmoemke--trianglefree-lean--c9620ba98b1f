-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkFlow
public import TriangleFree.TurnMotion

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {agree : TipTest n m}

def tipAgree {k : ℕ} {H : Graph n k} {B : Word k} (ι : Fin m → Fin k)
    (R : H.TurnRule B) (z : Transcript n k) : TipTest n m :=
  fun v i j => R.signs z v false (Fin.castAdd 2 (ι i)) =
    R.signs z v false (Fin.castAdd 2 (ι j))

/-- The extra transfer is the sum of red and blue compensation, with
positive entries at receivers and negative entries at senders. -/
noncomputable def transfer (P : Model G β) (T : Finset (Fin n)) (a b : Fin n)
    (M N : Word m) (agree : TipTest n m) (i j : P.BookIndex T) : ℚ :=
  P.freight T a b (P.RedSend T M N agree) i j + P.freight T a b (P.BlueSend T M N agree) i j

theorem transfer_hub (i : ↥T) :
    (∑ j, P.transfer T a b M N agree (.inr i) j) = 0 := by
  simp only [transfer,sum_add_distrib,freight_hub,add_zero]

theorem transfer_book (l : P.Laws) (e : ↥(P.treeEdges T)) :
    (∑ j, P.transfer T a b M N agree (.inl e) j) =
      ((∑ K ∈ P.imports (P.RedSend T M N agree) e.val, P.pagePrice a b K) -
       (∑ K ∈ P.exports (P.RedSend T M N agree) e.val, P.pagePrice a b K)) +
      ((∑ K ∈ P.imports (P.BlueSend T M N agree) e.val, P.pagePrice a b K) -
       (∑ K ∈ P.exports (P.BlueSend T M N agree) e.val, P.pagePrice a b K)) := by
  simp only [transfer,sum_add_distrib]
  exact congrArg₂ (· + ·) (red_between.total l e) (blue_between.total l e)

theorem transfer_missing (l : P.Laws) (e : ↥(P.treeEdges T)) (miss : M e.val = false)
    (off : N e.val = false) :
    (∑ j, P.transfer T a b M N agree (.inl e) j) =
      -(∑ K ∈ P.exports (P.RedSend T M N agree) e.val, P.pagePrice a b K) -
       (∑ K ∈ P.exports (P.BlueSend T M N agree) e.val, P.pagePrice a b K) := by
  have red : P.imports (P.RedSend T M N agree) e.val = ∅ := by
    refine eq_empty_of_forall_notMem fun K h => ?_
    obtain ⟨_,_,_,_,_,_,_,on,_⟩ := mem_filter.mp h
    exact Bool.false_ne_true (miss.symm.trans on)
  have blue : P.imports (P.BlueSend T M N agree) e.val = ∅ := by
    refine eq_empty_of_forall_notMem fun K h => ?_
    obtain ⟨_,_,_,_,_,_,_,_,on,_⟩ := mem_filter.mp h
    exact Bool.false_ne_true (off.symm.trans on)
  rw [transfer_book l,red,blue,sum_empty,zero_sub,zero_sub,sub_eq_add_neg]

theorem transfer_live (l : P.Laws) (e : ↥(P.treeEdges T)) (live : tint M N e.val = true) :
    (∑ j, P.transfer T a b M N agree (.inl e) j) =
      (∑ K ∈ P.imports (P.RedSend T M N agree) e.val, P.pagePrice a b K) +
      (∑ K ∈ P.imports (P.BlueSend T M N agree) e.val, P.pagePrice a b K) := by
  have red : P.exports (P.RedSend T M N agree) e.val = ∅ := by
    refine eq_empty_of_forall_notMem fun K h => ?_
    obtain ⟨_,_,_,_,_,miss,off,_⟩ := mem_filter.mp h
    simp [tint,miss,off] at live
  have blue : P.exports (P.BlueSend T M N agree) e.val = ∅ := by
    refine eq_empty_of_forall_notMem fun K h => ?_
    obtain ⟨_,_,_,_,_,miss,off,_⟩ := mem_filter.mp h
    simp [tint,miss,off] at live
  rw [transfer_book l,red,blue,sum_empty,sub_zero,sub_zero]

end TriangleFree.Forest.Model
