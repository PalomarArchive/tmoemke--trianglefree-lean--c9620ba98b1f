-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireTreeJoint

@[expose] public section

/-! Any fixed choice using the three local neighborhoods of a selected
chord gives genuine cancelling transfers on the two completed charts.
A fixed fallback partner makes the rule total. Proper choices of an
incident tree edge are unchanged. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x y z : Transcript n k} {V W : Finset (Fin n)} {edge : Fin m → Fin k}

abbrev PageRule (H : Graph n m) (k : ℕ) :=
  ∀ K : H.Page, (↥K.sites → Transcript n k) → Fin m

noncomputable def proposed (G : Graph n k) (M : Word k) (q : PageRule H k)
    (x : Transcript n k) (K : H.Page) : Fin m :=
  q K fun i => G.localStars M i.val x

noncomputable def pageChoice (P : Model H β) (T : Finset (Fin n)) (G : Graph n k)
    (M : Word k) (q : PageRule H k) (x : Transcript n k) (K : H.Page) : Fin m :=
  let e := proposed G M q x K
  if e ∈ P.treeEdges T ∧ e ∈ K.val then e else P.anchor T K

theorem pageChoice_partners (P : Model H β) (T : Finset (Fin n)) (G : Graph n k)
    (M : Word k) (q : PageRule H k) (x : Transcript n k) (edge : Fin m → Fin k) :
    P.Partners T (reported x ∘ edge) (P.pageChoice T G M q x) := by
  intro K hk
  unfold pageChoice
  dsimp only
  split
  · assumption
  exact P.anchor_mem hk

theorem joint_choice (l : P.Laws) (same : ∀ i, H.edge i = G.edge (edge i))
    (ok : G.Admissible M z) (q : PageRule H k)
    {e : ↥(P.treeEdges T)} (read : G.Completed M (P.bookSites T (.inl e)) V x z)
    {K : H.Page} (he : e.val ∈ K.val) :
    (K ∈ P.chords T (reported x ∘ edge) ↔ K ∈ P.chords T (reported z ∘ edge)) ∧
    (K ∈ P.chords T (reported x ∘ edge) →
      P.pageChoice T G M q x K = P.pageChoice T G M q z K) := by
  rw [P.chords_mask l T (reported x ∘ edge),P.chords_mask l T (reported z ∘ edge)]
  by_cases hk : K ∈ P.chords T (fun _ => true)
  · have ch := (P.chordOf_spec l hk).1
    have ne : P.chordOf T K ≠ e.val := fun eq => ch.not_tree l (eq.symm ▸ e.property)
    obtain ⟨sel,seen⟩ := read.page_edge same ok he ch.mem ne (mem_insert_self ..)
      (mem_insert_of_mem (mem_singleton_self _))
    refine ⟨and_congr_right (fun _ => by simp only [Function.comp_apply,sel]),?_⟩
    rintro ⟨_,on⟩
    have eq : proposed G M q x K = proposed G M q z K :=
      congrArg (q K) (funext fun i => read.local_eq (seen on i.property))
    simp only [pageChoice,eq]
  simp [hk]

theorem shared_choice (l : P.Laws) (same : ∀ i, H.edge i = G.edge (edge i))
    (ok : G.Admissible M z) (q : PageRule H k) {v u : P.BookIndex T}
    (left : G.Completed M (P.bookSites T v) V x z)
    (right : G.Completed M (P.bookSites T u) W y z) :
    P.SharedCharges T (reported x ∘ edge) (reported y ∘ edge)
      (P.pageChoice T G M q x) (P.pageChoice T G M q y) v u := by
  rcases v with e|i <;> rcases u with f|j
  · intro K he hf
    obtain ⟨p,hp⟩ := joint_choice l same ok q left he
    obtain ⟨r,hr⟩ := joint_choice l same ok q right hf
    have iff := p.trans r.symm
    exact ⟨iff,fun h => ⟨rfl,(hp h).trans (hr (iff.mp h)).symm⟩⟩
  all_goals trivial

theorem reassign_joint (a b : Fin n) (l : P.Laws) (same : ∀ i, H.edge i = G.edge (edge i))
    {r : H.Page → Fin m} (hr : P.Partners T (M ∘ edge) r)
    (ok : G.Admissible M z) (q : PageRule H k) {v u : P.BookIndex T}
    (left : G.Completed M (P.bookSites T v) V x z)
    (right : G.Completed M (P.bookSites T u) W y z) :
    P.reassign T a b (M ∘ edge) (reported x ∘ edge) r (P.pageChoice T G M q x) v u =
      -P.reassign T a b (M ∘ edge) (reported y ∘ edge) r (P.pageChoice T G M q y) u v :=
  reassign_reverse a b hr (P.pageChoice_partners T G M q x edge)
    (P.pageChoice_partners T G M q y edge) (shared_choice l same ok q left right)

end TriangleFree.Forest.Model
