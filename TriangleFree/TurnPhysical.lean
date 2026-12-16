-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.TurnPhysicalBase

@[expose] public section

/-! Composition of disjoint groups into a single physical star, with
unchanged logical positions and zero signals allowed outside the cover. -/
namespace TriangleFree.Wiring.LocalTurn
open Finset
variable {r q : ℕ} {X Y : Word r} {z : Fin r → ℤ} {f : Fin r → Fin r}
    {W : Word q} {u : Vec q} {g g' : Finset (Fin r)} {s s' : Finset (Fin q)}
    {ι : Type*} {I : Finset ι} {G : ι → Finset (Fin r)} {S : ι → Finset (Fin q)}
    (h : LocalTurn X Y z f)

namespace Physical

theorem union (a : Physical X Y z W u g s) (b : Physical X Y z W u g' s')
    (dg : Disjoint g g') (ds : Disjoint s s') :
    Physical X Y z W u (g ∪ g') (s ∪ s') := by
  constructor
  · rw [sum_union dg,sum_union ds,a.total,b.total]
  · exact fun j hj => (mem_union.mp hj).elim (a.unit j) (b.unit j)
  rw [sum_union dg,sum_union ds,a.changes,b.changes]

theorem partition (parts : ∀ i ∈ I, Physical X Y z W u (G i) (S i))
    (dg : (↑I : Set ι).PairwiseDisjoint G) (ds : (↑I : Set ι).PairwiseDisjoint S) :
    Physical X Y z W u (I.biUnion G) (I.biUnion S) := by
  constructor
  · rw [sum_biUnion dg,sum_biUnion ds]
    exact sum_congr rfl fun i hi => (parts i hi).total
  · intro j hj
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hj
    exact (parts i hi).unit j mem
  rw [sum_biUnion dg,sum_biUnion ds]
  exact sum_congr rfl fun i hi => (parts i hi).changes

theorem embed {l : ℕ} {B : Word l} {a : Vec l}
    (part : Physical X Y z W u g s) (p : Fin q → Fin l) (inj : Set.InjOn p s)
    (old : ∀ j ∈ s, B (p j) = W j) (signal : ∀ j ∈ s, a (p j) = u j) :
    Physical X Y z B a g (s.image p) := by
  constructor
  · rw [sum_image inj,← part.total]
    exact sum_congr rfl signal
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [signal i hi]
    exact part.unit i hi
  rw [sum_image inj,← part.changes]
  exact sum_congr rfl fun j hj => by rw [sign,sign,signal j hj,old j hj]

include h in
theorem pad (part : Physical X Y z W u g s)
    (cover : ∀ i, i ∉ g → X i = Y i) (zero : ∀ j, j ∉ s → u j = 0) :
    Physical X Y z W u univ univ := by
  constructor
  · rw [← sum_subset (subset_univ s) (fun j _ hj => zero j hj),part.total]
    exact sum_subset (subset_univ g) fun i _ hi => by rw [h.off i (cover i hi),Int.cast_zero]
  · exact fun j _ ne => part.unit j (of_not_not fun hj => ne (zero j hj)) ne
  rw [← sum_subset (subset_univ s) (fun j _ hj => by rw [zero j hj,abs_zero,mul_zero]),
    part.changes]
  exact sum_subset (subset_univ g) fun i _ hi => (diff_zero_iff X Y i).mpr (cover i hi)

end Physical

include h in
theorem physical (full : Physical X Y z W u univ univ) :
    (∑ j, u j) = 0 ∧ (∀ j, u j ≠ 0 → |u j| = 1) ∧ (∑ j, sign W j * |u j|) = 0 := by
  refine ⟨?_,fun j => full.unit j (mem_univ _),?_⟩
  · rw [full.total,h.sum_exits univ]
    simp [exits]
  rw [full.changes,h.diff_exits univ]
  simp [exits]

include h in
theorem physical_partition (parts : ∀ i ∈ I, Physical X Y z W u (G i) (S i))
    (dg : (↑I : Set ι).PairwiseDisjoint G) (ds : (↑I : Set ι).PairwiseDisjoint S)
    (cover : ∀ i, i ∉ I.biUnion G → X i = Y i) (zero : ∀ j, j ∉ I.biUnion S → u j = 0) :
    (∑ j, u j) = 0 ∧ (∀ j, u j ≠ 0 → |u j| = 1) ∧ (∑ j, sign W j * |u j|) = 0 :=
  h.physical (Physical.pad h (Physical.partition parts dg ds) cover zero)

end TriangleFree.Wiring.LocalTurn
