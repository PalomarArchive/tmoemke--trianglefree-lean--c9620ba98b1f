-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ZeroTransport

@[expose] public section

/-!
Under simultaneous projection a single bit change toggles the output
of its site, or the unchanged coordinate if it lies outside all sites.
-/
namespace TriangleFree.ParitySites

variable {m : ℕ} {L : List (ParitySite m)} {s t : ParitySite m} {i j : Fin m}

private theorem apart_of_ne (pair : L.Pairwise ParitySite.Apart)
    (hs : s ∈ L) (ht : t ∈ L) (ne : s ≠ t) : s.Apart t := by
  induction L with
  | nil => simp at hs
  | cons u L ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp hs with rfl | hs2
    · exact front _ ((List.mem_cons.mp ht).resolve_left ne.symm)
    rcases List.mem_cons.mp ht with rfl | ht
    · obtain ⟨a,b,c,d⟩ := front _ hs2
      exact ⟨a.symm,c.symm,b.symm,d.symm⟩
    exact ih tail hs2 ht

/-- The output coordinate changed by a single child toggle. -/
def Feeds (L : List (ParitySite m)) (i j : Fin m) :=
  (i = j ∧ ∀ s ∈ L, i ≠ s.i ∧ i ≠ s.j) ∨
    ∃ s ∈ L, j = s.i ∧ (i = s.i ∨ i = s.j)

theorem fed (L : List (ParitySite m)) (i : Fin m) : ∃ j, Feeds L i j := by
  by_cases h : ∃ s ∈ L, i = s.i ∨ i = s.j
  · obtain ⟨s,hs,eq⟩ := h
    exact ⟨s.i,.inr ⟨s,hs,rfl,eq⟩⟩
  exact ⟨i,.inl ⟨rfl,fun s hs => not_or.mp fun e => h ⟨s,hs,e⟩⟩⟩

theorem Feeds.coord (feed : Feeds L i j) (pair : L.Pairwise ParitySite.Apart)
    (hs : s ∈ L) : j ≠ s.j ∧ (j = s.i ↔ i = s.i ∨ i = s.j) := by
  rcases feed with ⟨rfl,off⟩ | ⟨t,ht,rfl,h⟩
  · obtain ⟨a,b⟩ := off s hs
    exact ⟨b,by simp [a,b]⟩
  by_cases eq : t = s
  · subst t
    exact ⟨s.distinct,iff_of_true rfl h⟩
  obtain ⟨a,b,c,d⟩ := apart_of_ne pair ht hs eq
  exact ⟨b,iff_of_false a (by rcases h with rfl | rfl <;> simp [a,b,c,d])⟩

theorem Feeds.toggle (feed : Feeds L i j) (pair : L.Pairwise ParitySite.Apart) (X : Word m) :
    project L (flip X i i) = flip (project L X) j j := by
  funext k
  by_cases used : ∃ s ∈ L, k = s.i ∨ k = s.j
  · obtain ⟨s,hs,hk⟩ := used
    obtain ⟨ne,eq⟩ := feed.coord pair hs
    rcases hk with rfl | rfl
    · simp only [flip, (simultaneous pair _ s hs).1, or_self]
      by_cases a : i = s.i
      · have b := eq.mpr (.inl a)
        subst i
        simp [b,s.distinct.symm]
      by_cases b : i = s.j
      · have c := eq.mpr (.inr b)
        subst i
        simp [c,s.distinct]
      have c := mt eq.mp (not_or.mpr ⟨a,b⟩)
      simp [Ne.symm c,Ne.symm a,Ne.symm b]
    · simp [flip, (simultaneous pair _ s hs).2,Ne.symm ne]
  have off : ∀ s ∈ L, k ≠ s.i ∧ k ≠ s.j := fun s hs => not_or.mp fun h => used ⟨s,hs,h⟩
  have eq : k = i ↔ k = j := by
    rcases feed with ⟨rfl,_⟩ | ⟨s,hs,rfl,rfl | rfl⟩
    · rfl
    · rfl
    exact iff_of_false (off _ hs).2 (off _ hs).1
  simp [flip,outside off,eq]

private theorem split_flip (X : Word m) {a b : Fin m} (ne : a ≠ b) :
    flip X a b = flip (flip X a a) b b := by
  funext k
  by_cases h : k = a
  · subst k
    simp [flip,ne]
  simp [flip,h]

theorem flip_at (pair : L.Pairwise ParitySite.Apart) (hs : s ∈ L) (X : Word m) :
    project L (flip X s.i s.j) = project L X := by
  have a : Feeds L s.i s.i := .inr ⟨s,hs,rfl,.inl rfl⟩
  have b : Feeds L s.j s.i := .inr ⟨s,hs,rfl,.inr rfl⟩
  rw [split_flip X s.distinct,b.toggle pair,a.toggle pair]
  funext k
  by_cases h : k = s.i <;> simp [flip,h]

theorem flip_other (pair : L.Pairwise ParitySite.Apart) (hs : s ∈ L)
    (hi : i ≠ s.i) (hj : i ≠ s.j) (feed : Feeds L i j) :
    s.i ≠ j ∧ ∀ X, project L (flip X s.i i) = flip (project L X) s.i j := by
  have a : Feeds L s.i s.i := .inr ⟨s,hs,rfl,.inl rfl⟩
  have b : s.i ≠ j := Ne.symm (mt (feed.coord pair hs).2.mp (not_or.mpr ⟨hi,hj⟩))
  exact ⟨b,fun X => by rw [split_flip X hi.symm,feed.toggle pair,a.toggle pair,← split_flip _ b]⟩

end TriangleFree.ParitySites
