-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireSepFamily

@[expose] public section

namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {n m : ℕ}

namespace Separation
variable {G : Graph n m} (T : Finset G.Page)

def ordinary : Finset (Fin m) := (T.biUnion Subtype.val)ᶜ

theorem mem_ordinary {e : Fin m} : e ∈ ordinary T ↔ ∀ K ∈ T, e ∉ K.val := by
  simp only [ordinary,mem_compl,mem_biUnion,not_exists,not_and]

abbrev Index := ↥T ⊕ ↥(ordinary T)

def block : Index T → Finset (Fin m)
  | .inl K => K.val.val
  | .inr e => {e.val}

def admissible : Index T → Word m → Prop
  | .inl K, X => ¬∀ e ∈ K.val.val, X e = true
  | .inr _, _ => True

theorem avoids_iff (X : Word m) :
    G.Avoids T X ↔ ∀ i, admissible T i X := by
  constructor
  · intro h i
    cases i with
    | inl K => exact h _ K.property
    | inr _ => trivial
  exact fun h K hk => h (.inl ⟨K,hk⟩)

theorem partition (sep : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → Disjoint K.val L.val) :
    Tile.Partition (block T) := by
  intro e
  by_cases h : e ∈ ordinary T
  · refine ⟨.inr ⟨e,h⟩,mem_singleton_self _,?_⟩
    rintro (K|f) mem
    · exact ((mem_ordinary T).mp h _ K.property mem).elim
    exact congrArg Sum.inr (Subtype.ext (mem_singleton.mp mem).symm)
  obtain ⟨K,hK,he⟩ := mem_biUnion.mp (notMem_compl.mp h)
  refine ⟨.inl ⟨K,hK⟩,he,?_⟩
  rintro (L|f) mem
  · apply congrArg Sum.inl
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (sep _ L.property _ hK ne) mem he
  exact (h ((mem_singleton.mp mem).symm ▸ f.property)).elim

end Separation
end TriangleFree.Wiring
