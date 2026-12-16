-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Contraction

@[expose] public section

/-! Laminarity under repeated contractions. A frontier contains the
currently available arguments at real gates, encoded as parity tests.
Two arguments can be consumed only if both are on this frontier. -/
namespace TriangleFree.Dual
variable {n m k : ℕ} {W : Wires n m} {H : Family n m} {A B r : Row n m}
  {a b t : Test n m}

def InsideOrApart (s t : Test n m) : Prop :=
  s.1 = t.1 → s.2.1 ⊆ t.2.1 ∨ Disjoint s.2.1 t.2.1

def Apart (s t : Test n m) : Prop :=
  s.1 = t.1 → Disjoint s.2.1 t.2.1

structure Frontier (H : Family n m) (A : Row n m) : Prop where
  separate : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Apart a b
  old : ∀ r ∈ H, ∀ s ∈ r, ∀ t ∈ A, InsideOrApart s t

theorem Frontier.subset (f : Frontier H A) (sub : B ⊆ A) : Frontier H B :=
  ⟨fun _ ha _ hb => f.separate _ (sub ha) _ (sub hb),
    fun _ hr _ hs _ ht => f.old _ hr _ hs _ (sub ht)⟩

theorem apart_join (gate : a.1 = b.1) (ha : Apart t a) (hb : Apart t b)
    (d : ZMod 2) : Apart t (joinTest a b d) := by
  intro eq
  exact Finset.disjoint_union_right.mpr ⟨ha eq, hb (eq.trans gate)⟩

theorem inside_join (gate : a.1 = b.1) (ha : InsideOrApart t a) (hb : InsideOrApart t b)
    (d : ZMod 2) : InsideOrApart t (joinTest a b d) := by
  intro eq
  rcases ha eq with sub | dj
  · exact Or.inl (sub.trans Finset.subset_union_left)
  rcases hb (eq.trans gate) with sub | dj'
  · exact Or.inl (sub.trans Finset.subset_union_right)
  exact Or.inr (Finset.disjoint_union_right.mpr ⟨dj,dj'⟩)

theorem Frontier.join (f : Frontier H A) (ha : a ∈ A) (hb : b ∈ A)
    (gate : a.1 = b.1) (d : ZMod 2) :
    Frontier H (insert (joinTest a b d) ((A.erase a).erase b)) := by
  let R := (A.erase a).erase b
  have sub : R ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have old (u) (hu : u ∈ R) : Apart u (joinTest a b d) := by
    obtain ⟨ub, rest⟩ := Finset.mem_erase.mp hu
    obtain ⟨ua, m⟩ := Finset.mem_erase.mp rest
    exact apart_join gate (f.separate u m a ha ua) (f.separate u m b hb ub) d
  constructor
  · intro s hs t ht ne
    rcases Finset.mem_insert.mp hs with eq | ms <;> rcases Finset.mem_insert.mp ht with eq' | mt
    · exact (ne (eq.trans eq'.symm)).elim
    · subst s; exact fun h => (old t mt h.symm).symm
    · subst t; exact old s ms
    · exact f.separate s (sub ms) t (sub mt) ne
  · intro u hu s hs t ht
    rcases Finset.mem_insert.mp ht with eq | rest
    · subst t; exact inside_join gate (f.old u hu s hs a ha) (f.old u hu s hs b hb) d
    · exact f.old u hu s hs t (sub rest)

inductive Edit : Row n m → Row n m → Prop
  | keep (A : Row n m) : Edit A A
  | drop {A B C : Row n m} (prev : Edit A B) (sub : C ⊆ B) : Edit A C
  | merge {A B : Row n m} {a b : Test n m} (prev : Edit A B) (ha : a ∈ B) (hb : b ∈ B)
      (ne : a ≠ b) (gate : a.1 = b.1) (d : ZMod 2) :
      Edit A (insert (joinTest a b d) ((B.erase a).erase b))

theorem Edit.preserve (e : Edit A B) (h : Frontier H A) : Frontier H B := by
  induction e with
  | keep => exact h
  | drop _ sub ih => exact ih.subset sub
  | merge _ ha hb _ gate d ih => exact ih.join ha hb gate d

theorem Frontier.simple (f : Frontier H A) (p : Port n m) : cover A p ≤ 1 := by
  by_contra! h
  unfold cover at h
  rw [Finset.sum_boole, Nat.cast_id] at h
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp h
  obtain ⟨mx, gx, sx⟩ := Finset.mem_filter.mp hx
  obtain ⟨my, gy, sy⟩ := Finset.mem_filter.mp hy
  exact Finset.disjoint_left.mp (f.separate x mx y my ne (gx.symm.trans gy)) sx sy

theorem Frontier.install (f : Frontier H A) (sub : r ⊆ A) : Frontier (insert r H) A := by
  refine ⟨f.separate, ?_⟩
  intro u hu x hx y hy
  rcases Finset.mem_insert.mp hu with eq | hold
  · subst u
    by_cases h : x = y
    · subst x; exact fun _ => Or.inl (Finset.Subset.refl _)
    · exact fun gate => Or.inr (f.separate _ (sub hx) _ hy h gate)
  · exact f.old u hold x hx y hy

theorem Frontier.add_laminar (f : Frontier H A) (hist : Laminar H) (sub : r ⊆ A) :
    Laminar (insert r H) := by
  intro u hu x hx v hv y hy gate
  rcases Finset.mem_insert.mp hv with eq | old
  · subst v
    exact (f.install sub).old u hu x hx y (sub hy) gate |>.imp_right Or.inr
  rcases Finset.mem_insert.mp hu with eq | old'
  · subst u
    rcases f.old v old y hy x (sub hx) gate.symm with inside | dj
    · exact Or.inr (Or.inl inside)
    · exact Or.inr (Or.inr dj.symm)
  exact hist _ old' _ hx _ old _ hy gate

/-- The actual new row is read off from a circuit. A sequence of
local changes gives the updated frontier. No hypothesis about the
new row's bias, wire coverage or laminarity is used. -/
theorem Circuit.install (C : Circuit W H k) (hist : ValidRows W H)
    (f : Frontier H A) (e : Edit A B) (live : C.row ⊆ B) :
    ValidRows W (insert C.row H) ∧ Frontier (insert C.row H) B := by
  have g := e.preserve f
  refine ⟨⟨g.add_laminar hist.1 live, ?_⟩, g.install live⟩
  intro u hu
  rcases Finset.mem_insert.mp hu with eq | mem
  · subst u
    exact row_of_odd (C.odd hist) (g.subset live).simple
  exact hist.2 _ mem

end TriangleFree.Dual
