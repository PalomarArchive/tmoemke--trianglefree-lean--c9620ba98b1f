-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkNeed

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N : Word m}
variable {pay : G.Page → Fin m} {t : Fin m}

theorem at_link (hit : G.Links i u v) : AtSite G i u := by
  rcases hit with h|h <;> simp [AtSite,h]

theorem site_ends (hit : G.Links i u v) (h : AtSite G i w) : w = u ∨ w = v := by
  rcases hit with h'|h' <;> simp [AtSite,h'] at h <;> tauto

/-- Each triangle has at most one possible partner for a specified
edge at a specified endpoint. -/
theorem page_mate (hi : i ∈ K.val) (hj : j ∈ K.val) (ht : t ∈ K.val)
    (ai : AtSite G i v) (aj : AtSite G j v) (at' : AtSite G t v)
    (ne : i ≠ j) (nt : i ≠ t) : j = t := by
  obtain ⟨u,h⟩ : ∃ u, G.Links i v u := by
    rcases ai with ha|ha
    · exact ⟨_,ha ▸ G.links_edge i⟩
    exact ⟨_,ha ▸ (G.links_edge i).symm⟩
  obtain ⟨x,a,b,h1,h2,eq⟩ := h.spokes K hi
  have off : ¬AtSite G b v := by
    intro hit
    rcases site_ends h2 hit with e|e
    · exact h.ne e
    exact h1.ne e
  have only (r) (mem : r ∈ K.val) (hit : AtSite G r v) (diff : i ≠ r) : r = a := by
    simp only [eq,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · exact (diff rfl).elim
    · rfl
    exact (off hit).elim
  exact (only j hj aj ne).trans (only t ht at' nt).symm

theorem Sight.page (s : P.Sight T M N K) : K ∈ P.T := (mem_chords.mp s.1).1

theorem Sight.ch (s : P.Sight T M N K) (l : P.Laws) :
    P.ChordAt T K (P.chordOf T K) := (P.chordOf_spec l s.1).1

theorem Sight.gone (s : P.Sight T M N K) (l : P.Laws) (hi : i ∈ K.val) :
    i ∈ P.removed T := by
  obtain ⟨_,_,_,f,_,H,hf,_⟩ := s.ch l
  exact mem_removed.mpr (.inr ⟨K,⟨s.page,f,H.swap.mem,hf⟩,hi⟩)

theorem chord_frame (l : P.Laws) (H : Frame K w u v c e f)
    (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T) (s : P.Sight T M N K) :
    P.chordOf T K = c :=
  (s.ch l).unique l ⟨w,u,v,e,f,H,he,hf⟩

end TriangleFree.Forest.Model
