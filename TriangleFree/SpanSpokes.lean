-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SpanBase

@[expose] public section

/-! The two spokes of each leaf are indexed independently. The same
fixed spoke group works for the reference and for every switched word. -/
namespace TriangleFree.Forest.Model
open Graph Finset Wiring
open scoped Classical
variable {n k : ℕ} {H : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {a b i : Fin n} {S T : Finset (Fin n)} {own : Fin k → Fin n}
    {d e : Fin k}

namespace HubPlan
variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
include R l ev

theorem sum_spokes {α : Type} [AddCommMonoid α] (he : e ∈ P.treeEdges T)
    (X : Word k) (c : Fin k → α) :
    (∑ j ∈ P.bookSpokes T X e, c j) =
    (∑ K ∈ P.fan T X e (H.edge e).1, c (spokeId e (H.edge e).1 K)) +
    (∑ K ∈ P.fan T X e (H.edge e).2, c (spokeId e (H.edge e).2 K)) := by
  have side : Disjoint (P.fanEdges T X e (H.edge e).1) (P.fanEdges T X e (H.edge e).2) := by
    rw [disjoint_left]
    intro g hg hg'
    obtain ⟨K,hk,eq⟩ := mem_image.mp hg
    obtain ⟨L,hl,eq'⟩ := mem_image.mp hg'
    exact (H.links_edge e).ne (R.spoke_inj l ev he he hk hl (eq.trans eq'.symm)).2.1
  rw [bookSpokes,sum_union side,R.sum_fanEdges l ev X he,R.sum_fanEdges l ev X he]

theorem tip_incidence (he : e ∈ P.treeEdges T) (out : i ∉ T) (X : Word k) :
    (∑ j ∈ P.bookSpokes T (fun _ => true) e, H.incidence i j * bit (X j)) =
      (tips e i (P.fan T X e (H.edge e).1) (P.fan T X e (H.edge e).2) : ℚ) := by
  obtain ⟨_,hu,hv⟩ := mem_treeEdges.mp he
  have cnt : (∑ j ∈ P.bookSpokes T X e, countAt H i j) =
      tips e i (P.fan T X e (H.edge e).1) (P.fan T X e (H.edge e).2) := by
    rw [R.sum_spokes l ev he,P.fan_tips X e hu out,P.fan_tips X e hv out]
    rfl
  rw [← cnt,← P.bookSpokes_filter T e X,sum_filter,Nat.cast_sum]
  exact sum_congr rfl fun j _ => by cases X j <;> simp [bit,countAt_cast]

theorem tip_partition (c : Fin k → ℚ)
    (off : ∀ j, (H.edge j).1 ∈ T → (H.edge j).2 ∈ T → c j = 0) :
    (∑ e : ↥(P.treeEdges T), ∑ j ∈ P.bookSpokes T (fun _ => true) e.val, c j) =
      ∑ j ∈ P.removed T, c j := by
  have rem := R.removed_sum l ev (fun _ => true) c
  simp only [sum_filter,↓reduceIte] at rem
  have tree : (∑ e ∈ P.treeEdges T, c e) = 0 :=
    sum_eq_zero fun e he => off e (mem_treeEdges.mp he).2.1 (mem_treeEdges.mp he).2.2
  have chords : (∑ K ∈ P.chords T (fun _ => true), c (P.chordOf T K)) = 0 :=
    sum_eq_zero fun _ hk => off _ (P.chordOf_spec l hk).1.hubs.1 (P.chordOf_spec l hk).1.hubs.2
  rw [rem,tree,chords,zero_add,zero_add,← sum_attach (P.treeEdges T)]
  exact sum_congr rfl fun e _ => R.sum_spokes l ev e.property _ c

end HubPlan
end TriangleFree.Forest.Model
