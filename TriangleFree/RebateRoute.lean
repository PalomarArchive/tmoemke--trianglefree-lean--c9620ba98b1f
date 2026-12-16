-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RebateSide

@[expose] public section

/-! A route through one endpoint of the central edge that avoids the
other endpoint has pair loss equal to the price at the endpoint it visits. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i j : Fin n} {V : Finset (Fin n)} {W B L : ℚ}

theorem Route.descend (r : P.Route i j V W B L) (l : P.Laws)
    (mark : P.Mark b i) (out : b ∉ V) : L = P.z i := by
  induction r generalizing b with
  | point => rfl
  | @step i k j U W B L e h g hn tail ih =>
    have bk : b ≠ k := fun eq => out (mem_insert_of_mem (eq.symm ▸ tail.first))
    have par := mark.child l ⟨e,h,g⟩ bk
    rw [ih par.1 hn,(l.prices par h).2.1,min_eq_left (l.increase par).le]

theorem Route.price_at (r : P.Route i j V W B L) (l : P.Laws) (ha : a ∈ V) :
    L ≤ P.z a := by
  induction r with
  | point => rw [mem_singleton.mp ha]
  | step h g hn tail ih =>
    rcases mem_insert.mp ha with rfl|ha
    · exact (min_le_left _ _).trans (P.rho_le l.exchange l.slack _ _)
    · exact (min_le_right _ _).trans (ih ha)

theorem Route.through (r : P.Route i j V W B L) (l : P.Laws)
    (_ab : P.Mark a b) (ba : P.Mark b a) (ha : a ∈ V) (out : b ∉ V) :
    P.rho a i = P.z a ∧ P.rho a j = P.z a ∧ P.rho i j = P.z a := by
  obtain ⟨_,sub,_,_,_,left⟩ := r.prefix_to ha
  obtain ⟨_,sub',_,_,_,right⟩ := r.suffix_inside (Subset.rfl : V ⊆ V) ha
  have rev := left.reverse l
  have ai := (rev.exact_loss l).2.2.trans (rev.descend l ba (fun h => out (sub h)))
  have aj := (right.exact_loss l).2.2.trans (right.descend l ba (fun h => out (sub' h)))
  refine ⟨ai,aj,le_antisymm ((r.exact_loss l).2.2.le.trans (r.price_at l ha)) ?_⟩
  have lower := P.rho_min l.exchange l.slack i a j
  rwa [P.rho_symm i a,ai,aj,min_self] at lower

end TriangleFree.Forest.Model
