-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.NetBlocksBase
public import TriangleFree.NetDegreeCount

@[expose] public section

/-! Identify the sum of doubled link degrees in a block with its visible
degree. Counting the two colors separately preserves common incidences. -/
namespace TriangleFree.Graph
open Visible Finset DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

theorem block_image (b : Bool) (R : Fin n → Fin n → Prop) (A : Finset (Fin n)) :
    G.block b R A =
      (univ.filter fun i => Link R A (G.edge i).1 (G.edge i).2).image
        (fun i => (Sum.inl (b,i) : DLink n m)) := by
  ext e
  constructor
  · intro he
    rcases e with ⟨a,i⟩|⟨v,t⟩
    · obtain ⟨rfl,h⟩ := (G.block_mem b R A a i).mp he
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · exact (G.block_slack b R A v t he).elim
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (G.block_mem b R A b i).mpr ⟨rfl,(mem_filter.mp hi).2⟩

theorem block_degree (M N : DoubleWord n m) (b : Bool) (A : Finset (Fin n)) (x : Fin n) :
    let R := G.unionAdj (side M b) (side N b)
    (∑ e ∈ G.block b R A, G.linkDegree M N e (b,x)) =
      multi (G.paint (side M b)) (G.paint (side N b)) (Link R A) (component R A) x := by
  intro R
  rw [G.block_image,sum_image]
  · simp only [linkDegree,ite_true,multiplicity,sum_add_distrib,net_slot_count,multi]
  · intro i _ j _ eq
    exact (Prod.mk.inj (Sum.inl.inj eq)).2

end TriangleFree.Graph
