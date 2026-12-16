-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPath

@[expose] public section

/-! Any terminal weight pulled through directed turns telescopes over
every collection of trails. A closed trail uses the same fallback at both
ends, so it remains a separate tag with zero boundary. -/
namespace TriangleFree.TurnPath
open Finset
open scoped Classical
variable {α β : Type*} {S : α → α → Prop} {i k : α}

noncomputable def beginAt (S : α → α → Prop) (f : α → β) (k : α) : β :=
  if h : ∃ i, tag S i = k ∧ Start S i then f h.choose else f k

noncomputable def endAt (S : α → α → Prop) (f g : α → β) (k : α) : β :=
  if h : ∃ i, tag S i = k ∧ Finish S i then g h.choose else f k

theorem Partial.begin_eq (h : Partial S) (f : α → β) (eq : tag S i = k) (start : Start S i) :
    beginAt S f k = f i := by
  have ex : ∃ j, tag S j = k ∧ Start S j := ⟨i,eq,start⟩
  rw [beginAt,dite_eq_left ex]
  exact congrArg f (h.unique_start (ex.choose_spec.1.trans eq.symm) ex.choose_spec.2 start)

theorem Partial.end_eq (h : Partial S) (f g : α → β) (eq : tag S i = k) (last : Finish S i) :
    endAt S f g k = g i := by
  have ex : ∃ j, tag S j = k ∧ Finish S j := ⟨i,eq,last⟩
  rw [endAt,dite_eq_left ex]
  exact congrArg g (h.unique_finish (ex.choose_spec.1.trans eq.symm) ex.choose_spec.2 last)

theorem sum_by_tag [Fintype α] [DecidableEq α] [AddCommMonoid β] (S : α → α → Prop)
    (a : α → β) (J : Finset α) :
    (∑ i with tag S i ∈ J, a i) = ∑ k ∈ J, ∑ i with tag S i = k, a i := by
  simp only [sum_filter]
  rw [sum_comm (s := J)]
  simp only [sum_ite_eq]

variable [AddCommGroup β]

theorem Partial.matched (h : Partial S) (p : α → β) (U : Finset α)
    (closed : ∀ i j, S i j → j ∈ U → i ∈ U) (j : α) (hj : j ∈ U) :
    p j = (if Start S j then p j else 0) + ∑ i ∈ U, if S i j then p j else 0 := by
  by_cases first : Start S j
  · simp [first,show ∀ i, ¬S i j from first]
  obtain ⟨i,step⟩ := not_forall_not.mp first
  rw [ite_eq_right first,zero_add,sum_eq_single_of_mem i (closed _ _ step hj),ite_eq_left step]
  exact fun b _ ne => ite_eq_right fun e => ne (h.pred e step)

theorem Partial.boundary (h : Partial S) (p q : α → β)
    (join : ∀ i j, S i j → q i = p j) (U : Finset α)
    (closed : ∀ i j, S i j → (i ∈ U ↔ j ∈ U)) :
    (∑ i ∈ U, (q i - p i)) = (∑ i ∈ U with Finish S i, q i) -
      ∑ i ∈ U with Start S i, p i := by
  have left := h.matched p U (fun i j s => (closed i j s).mpr)
  have right := h.reverse.matched q U (fun i j s => (closed j i s).mp)
  have eq : (∑ j ∈ U, ∑ i ∈ U, if S i j then p j else 0) =
      ∑ i ∈ U, ∑ j ∈ U, if Function.swap S j i then q i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold Function.swap
    by_cases s : S i j <;> simp [s,join i j]
  rw [sum_sub_distrib,sum_congr rfl right,sum_congr rfl left,
    sum_add_distrib,sum_add_distrib,eq,add_sub_add_right_eq_sub,sum_filter,sum_filter]
  rfl

variable [Fintype α] [DecidableEq α]

theorem Partial.ends_sum (h : Partial S) (p q : α → β) (k : α) :
    (∑ i with tag S i = k ∧ Finish S i, q i) - (∑ i with tag S i = k ∧ Start S i, p i) =
      endAt S p q k - beginAt S p k := by
  rcases h.ends k with ⟨no,none⟩ | ⟨⟨a,⟨ha,first⟩,ua⟩,⟨b,⟨hb,last⟩,ub⟩⟩
  · have x : ¬∃ i, tag S i = k ∧ Start S i := fun ⟨i,e,f⟩ => no i e f
    have y : ¬∃ i, tag S i = k ∧ Finish S i := fun ⟨i,e,f⟩ => none i e f
    have u (i) : ¬(tag S i = k ∧ Start S i) := fun hi => x ⟨i,hi⟩
    have v (i) : ¬(tag S i = k ∧ Finish S i) := fun hi => y ⟨i,hi⟩
    simp [beginAt,endAt,u,v]
  have A : (univ.filter fun i => tag S i = k ∧ Start S i) = {a} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨ua _,by rintro rfl; exact ⟨ha,first⟩⟩
  have B : (univ.filter fun i => tag S i = k ∧ Finish S i) = {b} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨ub _,by rintro rfl; exact ⟨hb,last⟩⟩
  rw [A,B,sum_singleton,sum_singleton,h.begin_eq p ha first,h.end_eq p q hb last]

theorem Partial.sum_tags_diff (h : Partial S) (p q : α → β)
    (join : ∀ i j, S i j → q i = p j) (J : Finset α) :
    (∑ i with tag S i ∈ J, (q i - p i)) = ∑ k ∈ J, (endAt S p q k - beginAt S p k) := by
  rw [sum_by_tag]
  refine sum_congr rfl fun k _ => ?_
  rw [h.boundary p q join _ (by intro i j step; simp only [mem_filter,mem_univ,tag_step step]),
    filter_filter,filter_filter,h.ends_sum]

theorem Partial.sum_tags (h : Partial S) (p q : α → β)
    (join : ∀ i j, S i j → q i + p j = 0) (J : Finset α) :
    (∑ i with tag S i ∈ J, (p i + q i)) =
      ∑ k ∈ J, (beginAt S p k + endAt S (fun i => -p i) q k) := by
  have neg (k) : beginAt S (fun i => -p i) k = -beginAt S p k := by
    unfold beginAt
    split <;> rfl
  have eq := h.sum_tags_diff (fun i => -p i) q
    (fun i j step => eq_neg_of_add_eq_zero_left (join i j step)) J
  simpa only [neg,sub_neg_eq_add,add_comm] using eq

end TriangleFree.TurnPath
