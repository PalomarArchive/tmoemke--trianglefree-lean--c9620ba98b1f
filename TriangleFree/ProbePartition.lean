-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeBlock

@[expose] public section

/-! Laminar grouping of directed trails with terminals. The partition
works for every number of terminals and arbitrary multiplicities. -/
namespace TriangleFree.Trails
open Finset
variable {E : Type} [DecidableEq E] {m : ℕ}

structure Groups (f g : E → Fin m) (I : Finset E) (L : Finset (Node m))
    (B : Finset (Finset E)) : Prop where
  cover : B.biUnion id = I
  separate : Set.PairwiseDisjoint (B : Set (Finset E)) id
  blocks : ∀ J ∈ B, Block f g L J
  counts : ∀ T ∈ L, ∑ J ∈ B, |net f g J T| = |net f g I T|

variable {f g : E → Fin m} {I : Finset E} {L : Finset (Node m)}
    {B : Finset (Finset E)} {up : Node m → Node m}

theorem Groups.subset (p : Groups f g I L B) {J : Finset E} (h : J ∈ B) :
    J ⊆ I := by
  intro i hi
  rw [← p.cover]
  exact mem_biUnion.mpr ⟨J,h,hi⟩

theorem Groups.sum {R : Type} [AddCommMonoid R] (p : Groups f g I L B) (h : E → R) :
    ∑ J ∈ B, ∑ i ∈ J, h i = ∑ i ∈ I, h i := by
  rw [← p.cover, sum_biUnion p.separate]
  rfl

theorem hierarchical (f g : E → Fin m) (H : Hierarchy L up) (I : Finset E) :
    ∃ B, Groups f g I L B := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅,by constructor <;> simp [net]⟩
    obtain ⟨J,sub,good,counts⟩ := block f g H ne
    obtain ⟨B,hB⟩ := ih (I \ J) (sdiff_ssubset sub good.nonempty)
    have dis (X : Finset E) (hx : X ∈ B) : Disjoint J X := by
      exact disjoint_left.mpr fun _ hj h => (mem_sdiff.mp (hB.subset hx h)).2 hj
    have fresh : J ∉ B := by
      intro hj
      obtain ⟨i,hi⟩ := good.nonempty
      exact disjoint_left.mp (dis J hj) hi hi
    refine ⟨insert J B, ?_, ?_, ?_, ?_⟩
    · rw [biUnion_insert,hB.cover,id_eq,union_sdiff_of_subset sub]
    · intro X hx Y hy n
      have dx : X = J ∨ X ∈ B := mem_insert.mp hx
      have dy : Y = J ∨ Y ∈ B := mem_insert.mp hy
      rcases dx with e | ex <;> rcases dy with d | ey
      · exact (n (e.trans d.symm)).elim
      · subst X; exact dis _ ey
      · subst Y; exact (dis _ ex).symm
      · exact hB.separate ex ey n
    · intro X hx
      rcases mem_insert.mp hx with rfl | hx
      · exact good
      · exact hB.blocks X hx
    · intro T ht
      rw [sum_insert fresh,hB.counts T ht,add_comm,counts T ht]

theorem grouping (f g : E → Fin m) (I : Finset E) (lam : Dual.Compatible L) :
    ∃ B, Groups f g I L B := by
  obtain ⟨K,parent,sub,H⟩ := hierarchy lam
  obtain ⟨B,p⟩ := hierarchical f g H I
  refine ⟨B,p.cover,p.separate,?_,fun T ht => p.counts T (sub ht)⟩
  intro J hj
  have q := p.blocks J hj
  exact ⟨q.nonempty,q.sources,q.targets,fun T ht => q.unit T (sub ht)⟩

end TriangleFree.Trails
