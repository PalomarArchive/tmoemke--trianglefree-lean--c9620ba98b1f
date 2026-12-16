-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkTransfer
public import TriangleFree.MarkAssignView

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {k : ℕ} {H : Graph n k} {ι : Fin m → Fin k} {B : Word k}
    {r s z : Transcript n k} {U V W : Finset (Fin n)} {c : Fin m}
    {q : ↥(P.treeEdges T)}


theorem dark_link (same : ∀ i, G.edge i = H.edge (ι i)) (ok : H.Admissible B z)
    (read : H.Completed B U V r z) (hu : u ∈ H.centers B (reported r) U V) (link : G.Links e u v) :
    (reported r ∘ ι) e = (reported z ∘ ι) e := by
  have act : H.Links (ι e) u v := by
    unfold Links at link ⊢
    rwa [← same]
  simpa only [act.paint,Function.comp_apply] using
    H.reported_paint_stable u read.inside ok.coherent ok.legal (read.queried hu) v

theorem dark_book_sites (h : G.Links q.val u v) :
    u ∈ P.bookSites T (.inl q) ∧ v ∈ P.bookSites T (.inl q) := by
  rcases h with a|a <;> simp [bookSites,a]

/-- At each of the two readers the endpoint of the charged chord is
visible at a center, even if the chord is present only at the reference. -/
theorem dark_read (same : ∀ i, G.edge i = H.edge (ι i)) (ok : H.Admissible B z)
    (read : H.Completed B (P.bookSites T (.inl q)) V r z)
    (D : Frame K w u v c e f) (pair : q.val = e ∨ q.val = f) :
    (reported r ∘ ι) e = (reported z ∘ ι) e ∧
    (reported r ∘ ι) f = (reported z ∘ ι) f ∧
    (reported r ∘ ι) c = (reported z ∘ ι) c ∧
    P.fan T (tint (B ∘ ι) (reported r ∘ ι)) e w =
      P.fan T (tint (B ∘ ι) (reported z ∘ ι)) e w ∧
    (((B ∘ ι) c = true ∨ (reported r ∘ ι) c = true) →
      u ∈ H.centers B (reported r) (P.bookSites T (.inl q)) V) := by
  let A := P.bookSites T (.inl q)
  have centers : A ⊆ H.centers B (reported r) A V :=
    fun _ h => mem_union_left _ (mem_union_left _ h)
  obtain ⟨hw,h⟩ : w ∈ A ∧ (v ∈ A ∨ u ∈ A) := by
    rcases pair with rfl|rfl
    · obtain ⟨x,y⟩ := dark_book_sites (q := q) D.F
      exact ⟨x,.inl y⟩
    obtain ⟨x,y⟩ := dark_book_sites (q := q) D.H
    exact ⟨x,.inr y⟩
  refine ⟨dark_link same ok read (centers hw) D.F,dark_link same ok read (centers hw) D.H,
    ?_,?_,?_⟩
  · rcases h with hv|hu
    · exact dark_link same ok read (centers hv) D.E.symm
    exact dark_link same ok read (centers hu) D.E
  · apply P.fan_agree
    intro i y L
    rw [tint,tint,dark_link same ok read (centers hw) L]
  intro act
  rcases h with hv|hu
  · have link : H.Links (ι c) v u := by
      unfold Links
      rw [← same]
      exact D.E.symm
    refine mem_union_right _ (mem_biUnion.mpr ⟨v,hv,H.mem_nearby.mpr ?_⟩)
    simpa only [unionAdj,link.paint,Function.comp_apply] using act
  exact centers hu

end TriangleFree.Forest.Model
