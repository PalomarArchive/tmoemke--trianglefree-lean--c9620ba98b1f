-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReferencePay

@[expose] public section

/-! A private partner carrying a selected chord is on no other
prescribed page. If it is absent, its only routed page must pay the
whole budget. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X : Word m} {K : G.Page}

theorem HubPlan.private_budget (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (off : X e = false) (pr : ¬P.Shared e) (hk : K ∈ P.routed T X e)
    (upper : ∀ p U V, P.BookFits T X e p U V →
      P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) +
      P.bookValue T own a b e p U V - P.oldSpokes T own X e ≤
        ∑ L ∈ P.routed T X e, P.pagePrice a b L) :
    P.pagePrice a b K = P.budget a b e := by
  obtain ⟨ch,ek⟩ := mem_routed.mp hk
  have sk := (mem_chords.mp ch).1
  have one (L) (hl : L ∈ P.T) (el : e ∈ L.val) : L = K :=
    by_contra fun ne => pr ⟨L,hl,K,sk,ne,el,ek⟩
  have single : P.routed T X e = {K} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr hk)
    intro L hl
    obtain ⟨c,el⟩ := mem_routed.mp hl
    exact mem_singleton.mpr (one L (mem_chords.mp c).1 el)
  have no_fans (u) : P.fan T X e u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro L hl
    obtain ⟨sl,_,_,_,_,_,H,_⟩ := mem_fan.mp hl
    obtain rfl := one L sl H.mem
    exact disjoint_left.mp (P.chords_disjoint_fan T X e u) ch hl
  have le := P.absent_budget off (by rw [single,card_singleton]) (no_fans _) (no_fans _) upper
  rw [single,sum_singleton] at le
  exact le_antisymm (R.prices l ev he sk ek).2.2.1 le

end TriangleFree.Forest.Model
