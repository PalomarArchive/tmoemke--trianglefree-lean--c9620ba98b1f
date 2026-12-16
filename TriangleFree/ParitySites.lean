-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Parity
public import TriangleFree.Complement

@[expose] public section

/-! Repeated projection at the sites of a real gate. We keep the original
coordinate set. Each mark occupies the first coordinate of its site and the
second coordinate is set to zero. -/
namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ} {S : Finset (Word m)} {F H K : Word m → 𝕂}
    {f g : Word m → Word m}

/-- Exact maximization over all feasible lifts of a projected word. -/
structure FiberMax (S : Finset (Word m)) (F : Word m → 𝕂) (f : Word m → Word m)
    (H : Word m → 𝕂) : Prop where
  bound : ∀ X ∈ S, F X ≤ H (f X)
  attained : ∀ U ∈ S.image f, ∃ X ∈ S, f X = U ∧ F X = H U

namespace FiberMax

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem comp (hf : FiberMax S F f H) (hg : FiberMax (S.image f) H g K) :
    FiberMax S F (g ∘ f) K := by
  refine ⟨fun X hx => (hf.bound X hx).trans (hg.bound _ (Finset.mem_image_of_mem f hx)), ?_⟩
  intro V hv
  rw [← Finset.image_image] at hv
  obtain ⟨U,hu,rfl,eu⟩ := hg.attained V hv
  obtain ⟨X,hx,rfl,ex⟩ := hf.attained U hu
  exact ⟨X,hx,rfl,ex.trans eu⟩

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem tight (hf : FiberMax S F f H) {X : Word m} (hx : MaxWord S F X) :
    MaxWord (S.image f) H (f X) ∧ H (f X) = F X := by
  have ub (U) (hu : U ∈ S.image f) : H U ≤ F X := by
    obtain ⟨Y,hy,_,eq⟩ := hf.attained U hu
    exact eq ▸ hx.2 Y hy
  have mem := Finset.mem_image_of_mem f hx.1
  exact ⟨⟨mem, fun V hv => (ub V hv).trans (hf.bound X hx.1)⟩,
    le_antisymm (ub _ mem) (hf.bound X hx.1)⟩

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem lift (hf : FiberMax S F f H) {U : Word m} (hu : MaxWord (S.image f) H U) :
    ∃ X, MaxWord S F X ∧ f X = U ∧ F X = H U := by
  obtain ⟨X,hx,rfl,h⟩ := hf.attained U hu.1
  exact ⟨X, ⟨hx, fun Y hy => (hf.bound Y hy).trans
    ((hu.2 _ (Finset.mem_image_of_mem f hy)).trans h.ge)⟩, rfl, h⟩

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem unique (hf : FiberMax S F f H) (hg : FiberMax S F g K)
    (e : ∀ X ∈ S, f X = g X) (U : Word m) (hu : U ∈ S.image f) :
    H U = K U := by
  obtain ⟨X,hx,rfl,ex⟩ := hf.attained U hu
  obtain ⟨Y,hy,ey,fy⟩ := hg.attained _ (Finset.mem_image_of_mem g hx)
  rw [← ex, e X hx, ← fy]
  have h := hf.bound Y hy
  rw [e Y hy, ey, ← e X hx, ← ex] at h
  exact le_antisymm ((hg.bound X hx).trans fy.ge) h

end FiberMax

structure ParitySite (m : ℕ) where
  i : Fin m
  j : Fin m
  distinct : i ≠ j
  reference : Bool

namespace ParitySite
variable (s : ParitySite m)

def mask : Word m := fun k => if k = s.i then s.reference else false

def project : Word m → Word m := complementWord s.mask ∘ parWord s.i s.j

noncomputable def score (S : Finset (Word m)) (F : Word m → 𝕂) (U : Word m) : 𝕂 :=
  parValue s.i s.j S F (complementWord s.mask U)

theorem mark (X : Word m) :
    s.project X s.i = xor s.reference (xor (X s.i) (X s.j)) := by
  simp [project, complementWord, parWord, mask]

theorem erased (X : Word m) : s.project X s.j = false := by
  simp [project, complementWord, parWord, mask, s.distinct.symm]

theorem outside (X : Word m) {k : Fin m} (hi : k ≠ s.i) (hj : k ≠ s.j) :
    s.project X k = X k := by
  simp [project, complementWord, parWord, mask, hi, hj]

/-- At the site the new bit records the parity of changes from the reference. -/
theorem mark_changes (A X : Word m) (ha : xor (A s.i) (A s.j) = s.reference) :
    s.project X s.i = xor (xor (A s.i) (X s.i)) (xor (A s.j) (X s.j)) := by
  rw [mark, ← ha]
  cases A s.i <;> cases A s.j <;> cases X s.i <;> cases X s.j <;> rfl

omit [IsStrictOrderedRing 𝕂] in
theorem fiber (S : Finset (Word m)) (F : Word m → 𝕂) :
    FiberMax S F s.project (s.score S F) := by
  constructor
  · intro X hx
    simp only [project, Function.comp_apply, score, complement_twice]
    exact le_parValue F hx
  intro U hu
  obtain ⟨Y, hy, rfl⟩ := Finset.mem_image.mp hu
  have mem : parWord s.i s.j Y ∈ parDomain s.i s.j S := Finset.mem_image_of_mem _ hy
  obtain ⟨X, hx, eq, he⟩ := parValue_attained F mem
  exact ⟨X, hx, by simp only [project, Function.comp_apply, eq],
    by simp only [score, project, Function.comp_apply, complement_twice, he]⟩

theorem exchange (h : Exchange S F) : Exchange (S.image s.project) (s.score S F) := by
  have a := exchange_complement (exchange_parValue s.distinct h) s.mask
  unfold parDomain at a
  rw [Finset.image_image] at a
  exact a

def Apart (t : ParitySite m) : Prop :=
  s.i ≠ t.i ∧ s.i ≠ t.j ∧ s.j ≠ t.i ∧ s.j ≠ t.j

theorem commute (t : ParitySite m) (h : s.Apart t) (X : Word m) :
    s.project (t.project X) = t.project (s.project X) := by
  obtain ⟨a,b,c,d⟩ := h
  funext k
  by_cases e : k = s.i
  · subst k
    rw [s.mark, t.outside _ a b, t.outside _ c d, t.outside _ a b, s.mark]
  by_cases q : k = s.j
  · subst k
    rw [s.erased, t.outside _ c d, s.erased]
  rw [s.outside _ e q]
  by_cases g : k = t.i
  · subst k
    rw [t.mark, t.mark, s.outside _ a.symm c.symm, s.outside _ b.symm d.symm]
  by_cases z : k = t.j
  · subst k
    rw [t.erased, t.erased]
  rw [t.outside _ g z, t.outside _ g z, s.outside _ e q]

omit [IsStrictOrderedRing 𝕂] in
/-- Changing the order of two sites on disjoint arguments preserves the
maximum score of each feasible projected word. -/
theorem score_commute (t : ParitySite m) (h : s.Apart t)
    (S : Finset (Word m)) (F : Word m → 𝕂) (U : Word m)
    (hu : U ∈ S.image (s.project ∘ t.project)) :
    s.score (S.image t.project) (t.score S F) U =
      t.score (S.image s.project) (s.score S F) U :=
  ((t.fiber S F).comp (s.fiber _ _)).unique ((s.fiber S F).comp (t.fiber _ _))
    (fun X _ => s.commute t h X) U hu

end ParitySite
namespace ParitySites

def project : List (ParitySite m) → Word m → Word m
  | [] => id
  | s :: L => project L ∘ s.project

noncomputable def score : List (ParitySite m) → Finset (Word m) → (Word m → 𝕂) → Word m → 𝕂
  | [], _, F => F
  | s :: L, S, F => score L (S.image s.project) (s.score S F)

omit [IsStrictOrderedRing 𝕂] in
/-- Maximizing successively gives the maximum over every original lift,
including for nested substitutions. -/
theorem fiber (L : List (ParitySite m)) (S : Finset (Word m)) (F : Word m → 𝕂) :
    FiberMax S F (project L) (score L S F) := by
  induction L generalizing S F with
  | nil =>
    refine ⟨fun _ _ => le_rfl, ?_⟩
    intro U hu
    exact ⟨U, by simpa [project] using hu, rfl, rfl⟩
  | cons s L ih =>
    exact (s.fiber S F).comp (ih _ _)

theorem exchange (L : List (ParitySite m)) (h : Exchange S F) :
    Exchange (S.image (project L)) (score L S F) := by
  induction L generalizing S F with
  | nil => simpa [project, score] using h
  | cons s L ih =>
    rw [project, ← Finset.image_image, score]
    exact ih (s.exchange h)

omit [IsStrictOrderedRing 𝕂] in
/-- The adjusted score can incorporate frozen prices on any original
arguments. Projecting an optimal word preserves tightness and its value. -/
theorem tight (L : List (ParitySite m)) (p : Prices 𝕂 m)
    {X : Word m} (hx : MaxWord S (adjust F p) X) :
    MaxWord (S.image (project L)) (score L S (adjust F p)) (project L X) ∧
      score L S (adjust F p) (project L X) = adjust F p X :=
  (fiber L S _).tight hx

theorem valuation (L : List (ParitySite m)) (p : Prices 𝕂 m) (h : Exchange S F) :
    EvenDomain (S.image (project L)) ∧
      Exchange (S.image (project L)) (score L S (adjust F p)) := by
  have he := exchange L (exchange_adjust h p)
  exact ⟨even_of_exchange he, he⟩

theorem outside {L : List (ParitySite m)} {k : Fin m}
    (h : ∀ s ∈ L, k ≠ s.i ∧ k ≠ s.j) (X : Word m) :
    project L X k = X k := by
  induction L generalizing X with
  | nil => rfl
  | cons s L ih =>
    obtain ⟨a,b⟩ := h s (by simp)
    rw [project, Function.comp_apply, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    exact s.outside X a b

/-- At disjoint sites the fresh bits are precisely the individual marks
computed on the original word, and all retired coordinates are zero. -/
theorem simultaneous {L : List (ParitySite m)} (h : L.Pairwise ParitySite.Apart)
    (X : Word m) (s : ParitySite m) (hs : s ∈ L) :
    project L X s.i = xor s.reference (xor (X s.i) (X s.j)) ∧ project L X s.j = false := by
  induction L generalizing X with
  | nil => simp at hs
  | cons t L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    rw [project, Function.comp_apply]
    rcases List.mem_cons.mp hs with eq | hs
    · subst t
      have hi : ∀ t ∈ L, s.i ≠ t.i ∧ s.i ≠ t.j :=
        fun t ht => ⟨(ha t ht).1, (ha t ht).2.1⟩
      have hj : ∀ t ∈ L, s.j ≠ t.i ∧ s.j ≠ t.j := fun t ht => (ha t ht).2.2
      rw [outside hi, outside hj, s.mark, s.erased]
      exact ⟨rfl,rfl⟩
    obtain ⟨a,b,c,d⟩ := ha s hs
    have H := ih hb (t.project X) hs
    rw [t.outside _ a.symm c.symm, t.outside _ b.symm d.symm] at H
    exact H

theorem marks_zero {L : List (ParitySite m)} (h : L.Pairwise ParitySite.Apart)
    (A : Word m) (refs : ∀ s ∈ L, xor (A s.i) (A s.j) = s.reference) :
    ∀ s ∈ L, project L A s.i = false := by
  intro s hs
  rw [(simultaneous h A s hs).1, refs s hs]
  cases s.reference <;> rfl

end ParitySites
end TriangleFree
