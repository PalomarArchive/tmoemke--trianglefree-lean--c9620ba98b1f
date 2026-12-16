-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookColor

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f c : Fin m} {K L : G.Page} {M N : Word m}

omit [Fintype β] in
/-- All possible additional visible pages on a saturated partner edge
would have to use a leaf spoke from that endpoint. -/
theorem Frame.mark_pages (H : Frame K w u v c e f)
    (full : ∀ i x, G.Links i w x → tint M N i = true → i = e ∨ i = f ∨ x ∉ T)
    (hl : L ∈ P.T) (edge : e ∈ L.val) (see : ∀ i ∈ L.val, tint M N i = true) :
    L = K ∨ L ∈ P.fan T (tint M N) e w := by
  obtain ⟨x,i,j,hi,hj,eq⟩ := H.F.spokes L edge
  have on := see i (by simp [eq])
  rcases full i x hi on with rfl|rfl|out
  · exact (hj.ne (H.F.right_eq hi)).elim
  · obtain rfl := H.H.right_eq hi
    obtain rfl := hj.unique H.E.symm
    left
    apply Subtype.ext
    rw [eq,H.eq]
    ext t
    simp [or_comm,or_left_comm]
  have J : Frame L x w v e j i := ⟨H.F,hj.symm,hi.symm,by rw [eq,pair_comm]⟩
  exact Or.inr (J.fan_iff.mpr ⟨hl,out,on⟩)

/-- At a marked center, the two partners are exclusive and the other
book has no spokes here. Every additional visible page at the marked
book is a leaf of that book. -/
structure MarkCenter (P : Model G β) (T : Finset (Fin n)) (M N : Word m)
    (K : G.Page) (w : Fin n) (e f : Fin m) : Prop where
  left : M e ≠ N e
  right : M f ≠ N f
  clear : P.fan T (tint M N) f w = ∅
  other : ∀ L ∈ P.T, f ∈ L.val → (∀ i ∈ L.val, tint M N i = true) → L = K
  base : ∀ L ∈ P.T, e ∈ L.val → (∀ i ∈ L.val, tint M N i = true) →
    L = K ∨ L ∈ P.fan T (tint M N) e w
  centered : ∀ L ∈ P.chords T (tint M N), e ∈ L.val →
    (∀ i ∈ L.val, tint M N i = true) → L = K

end TriangleFree.Forest.Model
