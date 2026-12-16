-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RecipeRound
public import TriangleFree.FrameLabels

@[expose] public section

/-!
The row of a contraction is new even among the hidden rows. The
new frame gives the interpretation of every live port at every
original word. It can therefore be used again at the next step.
-/
namespace TriangleFree.Search.Layout.Round
open TriangleFree.Dual
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {H : Family n m} {L : Layout (Port n m)}
    {f : MapAt n m} (T : L.Round k) (E : Frame W H L f)
    (b : Port n m ⊕ Port n m → Bool) (pos : 0 < k)

theorem fresh_image : T.fresh.image (T.renew E.lab b) = Finset.univ.biUnion (T.out E.lab b) := by
  ext t
  constructor
  · intro ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨i,hi⟩ := T.mem_fresh.mp hp
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hi⟩
  intro ht
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image_of_mem _ (T.mem_fresh.mpr ⟨i,hp⟩)

theorem real_exists (pos : 0 < k) : ∃ i, T.visit i = none := by
  let i : Fin k := ⟨0,pos⟩
  cases h : T.visit i with
  | none => exact ⟨i,h⟩
  | some g =>
    obtain ⟨hg,_,_,q,hq,_,hr⟩ := T.center i g h
    have mark : L.marked q := ⟨g,hg,hq⟩
    refine ⟨CycleOdd.next i,T.is_real (p := q) ?_⟩
    rw [← T.C.wire,hr]
    simp [mate,mark]

theorem renew_old (g : Finset (Port n m)) (hg : g ∈ (T.next pos).groups) :
    g.image (T.renew E.lab b) ∈ insert (T.fresh.image (T.renew E.lab b)) H := by
  rcases (T.mem_next pos).mp hg with rfl | old
  · exact Finset.mem_insert_self _ _
  have eq : g.image (T.renew E.lab b) = g.image E.lab :=
    Finset.image_congr fun _ hp => T.renew_away E.lab b (T.untouched_away old hp)
  rw [eq]
  exact Finset.mem_insert_of_mem (E.old _ (T.mem_untouched.mp old).1)

theorem avoid_site {p : Port n m} (off : T.away p) (live : L.live p)
    (i : Fin k) (real : T.visit i = none) :
    E.lab p ≠ label E.lab (T.C.left i) ∧ E.lab p ≠ label E.lab (T.C.right i) := by
  obtain ⟨u,v,hl,hr⟩ := T.real i real
  rw [hl,hr]
  constructor
  · intro eq
    exact (off i).1 (by rw [hl,E.inj p u live (T.live_left hl) eq])
  intro eq
  exact (off i).2 (by rw [hr,E.inj p v live (T.live_right hr) eq])

include pos in
theorem fresh_new (gate : T.AtGates) (across : T.Across b) (last : T.Last b) :
    T.fresh.image (T.renew E.lab b) ∉ H := by
  rw [T.fresh_image E b]
  obtain ⟨_,hi⟩ := T.real_exists pos
  exact (T.recipe E b pos gate across last).new_row hi

theorem renew_inj (gate : T.AtGates) (across : T.Across b) (last : T.Last b)
    (p q : Port n m) (hp : (T.next pos).live p) (hq : (T.next pos).live q)
    (eq : T.renew E.lab b p = T.renew E.lab b q) : p = q := by
  have recipe := T.recipe E b pos gate across last
  rcases T.live_cases pos p hp with ⟨off,lp⟩ | ⟨i,hl⟩ <;>
    rcases T.live_cases pos q hq with ⟨off',lq⟩ | ⟨j,hl'⟩
  · rw [T.renew_away E.lab b off,T.renew_away E.lab b off'] at eq
    exact E.inj p q lp lq eq
  · rw [T.renew_away E.lab b off,T.renew_left E.lab b hl'] at eq
    have mem : T.merged E.lab b j ∈ E.A := eq ▸ E.mem p lp
    exact (recipe.fresh (T.is_real hl') mem).elim
  · rw [T.renew_left E.lab b hl,T.renew_away E.lab b off'] at eq
    have mem : T.merged E.lab b i ∈ E.A := eq.symm ▸ E.mem q lq
    exact (recipe.fresh (T.is_real hl) mem).elim
  rw [T.renew_left E.lab b hl,T.renew_left E.lab b hl'] at eq
  have same : i = j := by_contra fun ne =>
    recipe.fresh_ne (T.is_real hl) (T.is_real hl') ne eq
  subst j
  exact Sum.inl.inj (hl.symm.trans hl')

theorem update (gate : T.AtGates) (across : T.Across b) (last : T.Last b)
    (A : Assignment n m) (bits : ∀ p : Port n m, b (.inl p) = A p.1 p.2) :
    ∃ E' : Frame W (insert (T.fresh.image (T.renew E.lab b)) H) (T.next pos) (T.mapped A f),
      E'.lab = T.renew E.lab b := by
  obtain ⟨V,edit,keep,live,hist⟩ := (T.recipe E b pos gate across last).install_live
  rw [← T.fresh_image E b] at hist live
  refine ⟨⟨V,hist,edit.nonempty_support E.size,T.renew E.lab b,?_,
    T.renew_gate E b pos gate,T.renew_inj E b pos gate across last,
    T.renew_reads E b pos gate A bits,T.renew_paired E b pos,T.renew_old E b pos⟩,rfl⟩
  intro p hp
  rcases T.live_cases pos p hp with ⟨off,lp⟩ | ⟨i,hl⟩
  · rw [T.renew_away E.lab b off]
    exact keep _ (E.mem p lp) (T.avoid_site E off lp)
  exact live (Finset.mem_image_of_mem _ (T.fresh_of_left hl))

end TriangleFree.Search.Layout.Round
