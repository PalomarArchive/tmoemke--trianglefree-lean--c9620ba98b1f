-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeArcs

@[expose] public section

/-! Project a simple cycle to a nonempty group of actual trails.
At every laminar cut the group has net zero or one in the original
direction. Repeated tails or heads are excluded by simplicity. -/
namespace TriangleFree.Trails
open Finset
variable {E : Type} {m : ℕ} {f g : E → Fin m} {I : Finset E}
    {L : Finset (Node m)} {up : Node m → Node m} {B : Finset (E ⊕ Node m)}

theorem Cycle.cut (c : Cycle (tail f g I up) (head f g I up) B)
    (H : Hierarchy L up) (sub : B ⊆ augmented f g I L) {T : Node m} (ht : T ∈ L) :
    net f g B.toLeft T =
      if T ∈ B.toRight then (if 0 < net f g I T then 1 else -1) else 0 := by
  have bal := c.balance (below T)
  rw [← toLeft_disjSum_toRight (u := B), sum_disjSum] at bal
  have member : ∀ U ∈ B.toRight, U ∈ L ∧ net f g I U ≠ 0 :=
    fun U hu => mem_filter.mp (inr_mem_disjSum.mp (sub (mem_toRight.mp hu)))
  have eq : ∑ U ∈ B.toRight,
      (below T (head f g I up (.inr U)) - below T (tail f g I up (.inr U))) =
      ∑ U ∈ B.toRight, if U = T then (if 0 < net f g I T then (-1:ℤ) else 1) else 0 :=
    sum_congr rfl fun U hu =>
      arc_cut f g I H (member U hu).1 (member U hu).2 ht
  rw [eq, sum_ite_eq'] at bal
  change net f g B.toLeft T + _ = 0 at bal
  split_ifs at bal ⊢ <;> omega

theorem Cycle.nonempty_left (c : Cycle (tail f g I up) (head f g I up) B)
    (H : Hierarchy L up) (sub : B ⊆ augmented f g I L) : B.toLeft.Nonempty := by
  obtain ⟨i | T,hi⟩ := c.nonempty
  · exact ⟨i,mem_toLeft.mpr hi⟩
  · have eq := c.cut H sub (mem_filter.mp (inr_mem_disjSum.mp (sub hi))).1
    rw [ite_eq_left (mem_toRight.mpr hi)] at eq
    by_contra! h
    simp [net,h] at eq
    split at eq <;> omega

structure Block (f g : E → Fin m) (L : Finset (Node m)) (J : Finset E) : Prop where
  nonempty : J.Nonempty
  sources : Set.InjOn f J
  targets : Set.InjOn g J
  unit : ∀ T ∈ L, |net f g J T| ≤ 1

theorem block [DecidableEq E] (f g : E → Fin m) (H : Hierarchy L up) (h : I.Nonempty) :
    ∃ J ⊆ I, Block f g L J ∧ ∀ T ∈ L,
      |net f g (I \ J) T| + |net f g J T| = |net f g I T| := by
  obtain ⟨C,sub,c⟩ := extract f g I H h
  have incl : C.toLeft ⊆ I := (subset_disjSum.mp sub).1
  refine ⟨C.toLeft,incl,⟨c.nonempty_left H sub,?_,?_,?_⟩,?_⟩
  · intro i hi j hj eq
    exact Sum.inl.inj (c.sources (mem_toLeft.mp hi) (mem_toLeft.mp hj)
      (congrArg (fun x => ({x} : Node m)) eq))
  · intro i hi j hj eq
    exact Sum.inl.inj (c.targets (mem_toLeft.mp hi) (mem_toLeft.mp hj)
      (congrArg (fun x => ({x} : Node m)) eq))
  · intro T ht
    rw [c.cut H sub ht]
    split_ifs <;> norm_num
  · intro T ht
    have eq : net f g (I \ C.toLeft) T + net f g C.toLeft T = net f g I T :=
      sum_sdiff incl
    have part := c.cut H sub ht
    by_cases mem : T ∈ C.toRight
    · have nz := (mem_filter.mp (inr_mem_disjSum.mp (sub (mem_toRight.mp mem)))).2
      rw [ite_eq_left mem] at part
      split at part
      · rw [abs_of_nonneg (show 0 ≤ net f g (I \ C.toLeft) T by omega),
          abs_of_nonneg (show 0 ≤ net f g C.toLeft T by omega),
          abs_of_nonneg (show 0 ≤ net f g I T by omega),eq]
      · rw [abs_of_nonpos (show net f g (I \ C.toLeft) T ≤ 0 by omega),
          abs_of_nonpos (show net f g C.toLeft T ≤ 0 by omega),
          abs_of_nonpos (show net f g I T ≤ 0 by omega)]
        omega
    · rw [ite_eq_right mem] at part
      rw [← eq,part,abs_zero,add_zero,add_zero]

end TriangleFree.Trails
