-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Propagation
public import TriangleFree.Primitive

@[expose] public section

/-! Every subgraph of a generic search graph has at most as many wires
as vertices. Only connectivity of the turn components is used. -/
namespace TriangleFree.Search
variable {P V E : Type*} [Fintype P] [DecidableEq P]
  {R : P → P → Prop} {s : P → ℤ} {mate : P → P}

/-- v names turn components and w names wires. Any chosen set B of
wires with endpoints in U is allowed. Unused ports do not require
individual wire names as long as they do not carry a name in B. -/
theorem density [Fintype V] (gen : Generic R s mate) (hs : ∀ p, s p * s p = 1)
    (v : P → V) (root : V → P) (conn : ∀ p, Relation.EqvGen R p (root (v p)))
    (w : P → E) (paired : ∀ p, w p = w (mate p))
    (U : Finset V) (B : Finset E)
    (used : ∀ e ∈ B, ∃ p, w p = e) (ends : ∀ p, w p ∈ B → v p ∈ U) :
    B.card ≤ U.card := by
  classical
  by_contra! less
  choose c _ link using fun p => propagate hs (conn p)
  let A (a : ↥U) (e : ↥B) : ℤ :=
    ∑ p, if v p = a.val ∧ w p = e.val then c p else 0
  obtain ⟨y, hy, e, odd⟩ := primitive_kernel A (by simpa using less)
  let z (p : P) := ∑ b : ↥B, if w p = b.val then y b else 0
  have bal (a : V) : ∑ p, (if v p = a then z p * c p else 0) = 0 := by
    by_cases ha : a ∈ U
    · have h := hy ⟨a,ha⟩
      simp only [A, Finset.sum_mul] at h
      rw [Finset.sum_comm] at h
      refine Eq.trans ?_ h
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : v p = a
      · simp [hp, z, Finset.mul_sum, mul_ite, mul_comm]
      · simp [hp]
    · apply Finset.sum_eq_zero
      intro p _
      by_cases hp : v p = a
      · have nw (b : ↥B) : w p ≠ b.val :=
          fun he => ha (hp ▸ ends p (he.symm ▸ b.property))
        simp [z, nw]
      · simp [hp]
  have change := realize v root c link z bal
  have consistent (p : P) : z p = z (mate p) := by
    simp only [z, paired p]
  obtain ⟨p,hp⟩ := used _ e.property
  have val : z p = y e := by
    unfold z
    rw [Finset.sum_eq_single e]
    · simp [hp]
    · intro b _ ne
      exact ite_eq_right (fun h => ne (Subtype.ext (h.symm.trans hp)))
    · simp
  exact gen _ change consistent p (val.symm ▸ odd)

/-- In particular, name just the vertices touched by the selected wires. -/
theorem incident_bound [Fintype V] (gen : Generic R s mate) (hs : ∀ p, s p * s p = 1)
    (v : P → V) (root : V → P) (conn : ∀ p, Relation.EqvGen R p (root (v p)))
    (w : P → E) (paired : ∀ p, w p = w (mate p))
    [DecidableEq V] [DecidableEq E] (B : Finset E) (used : ∀ e ∈ B, ∃ p, w p = e) :
    B.card ≤ ((Finset.univ.filter fun p => w p ∈ B).image v).card :=
  density gen hs v root conn w paired _ B used fun _ hp =>
    Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)

end TriangleFree.Search
