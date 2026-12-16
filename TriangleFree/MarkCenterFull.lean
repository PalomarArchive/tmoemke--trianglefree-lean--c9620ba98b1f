-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCenterFour
public import TriangleFree.BookColor
public import TriangleFree.ForwardPrivate

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f c : Fin m} {K L : G.Page} {M N : Word m}

/-- A mark, together with the two tree edges in its centered page,
exhausts the four incidence slots of the two words at the hub. -/
theorem HubPlan.mark_full (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hm : ∀ i, G.degree M i ≤ 2) (hn : ∀ i, G.degree N i ≤ 2)
    (H : Frame K w u v c e f) (he : e ∈ P.treeEdges T) (hf : f ∈ P.treeEdges T)
    (vis : ∀ i ∈ K.val, tint M N i = true) (mark : 2 ≤ (P.fan T (tint M N) e w).card) :
    M e ≠ N e ∧ M f ≠ N f ∧
    ∀ i x, G.Links i w x → tint M N i = true →
      i = e ∨ i = f ∨ ∃ L ∈ P.fan T (tint M N) e w, i = spokeId e w L := by
  obtain ⟨I,hI,J,hJ,ne⟩ := one_lt_card.mp mark
  let t := spokeId e w I
  let s := spokeId e w J
  have ts : t ≠ s := fun eq => ne (R.spoke_inj l ev he he hI hJ eq).2.2
  have nt : t ∉ P.treeEdges T := (P.spoke_removed he hI).2.2
  have ns : s ∉ P.treeEdges T := (P.spoke_removed he hJ).2.2
  have ef := H.F.apart H.H H.E.ne.symm
  have et : e ≠ t := fun eq => nt (eq ▸ he)
  have es : e ≠ s := fun eq => ns (eq ▸ he)
  have ft : f ≠ t := fun eq => nt (eq ▸ hf)
  have fs : f ≠ s := fun eq => ns (eq ▸ hf)
  let A : Finset (Fin m) := {e,f,t,s}
  have count : A.card = 4 := by simp [A,ef,et,es,ft,fs,ts]
  have spoke {W : G.Page} (h : W ∈ P.fan T (tint M N) e w) :
      (∃ x, G.Links (spokeId e w W) w x) ∧ tint M N (spokeId e w W) = true := by
    obtain ⟨_,x,_,_,_,_,J',sel⟩ := mem_fan.mp h
    rw [J'.spoke_id]
    exact ⟨⟨x,J'.H.symm⟩,sel⟩
  have inside (i) (hi : i ∈ A) :
      (∃ x, G.Links i w x) ∧ (M i = true ∨ N i = true) := by
    rw [← Bool.or_eq_true]
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨⟨_,H.F⟩,vis _ H.swap.mem⟩
    · exact ⟨⟨_,H.H⟩,vis _ H.turn.mem⟩
    · exact spoke hI
    exact spoke hJ
  obtain ⟨exclusive,full⟩ := Graph.four_distinct (hm w) (hn w) A count inside
  refine ⟨exclusive e (by simp [A]),exclusive f (by simp [A]),?_⟩
  intro i x link on
  have hi := full i x link (by simpa only [tint,Bool.or_eq_true] using on)
  simp only [A,mem_insert,mem_singleton] at hi
  rcases hi with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨I,hI,h⟩)
  exact .inr (.inr ⟨J,hJ,h⟩)

end TriangleFree.Forest.Model
