-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Transition
public import TriangleFree.Peel

@[expose] public section

/-!
Switch the first turn of a return, either at a real gate or at a
singleton center. Besides the new maximizing words we need the turns
that survive the switch. They allow us to shorten a return without
ever changing the fixed target bits.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {P : Type*} {p q : P} {b b' : P → Bool}

/-- The two indicated occurrences change, and no others. -/
structure PairChange (b b' : P → Bool) (p q : P) : Prop where
  left : b' p = !(b p)
  right : b' q = !(b q)
  elsewhere : ∀ x, x ≠ p → x ≠ q → b' x = b x

namespace Layout
variable {L : Layout P} {g : Finset P} {c : P → Bool}

private theorem group_unique_here {h} (hg : g ∈ L.groups) (hh : h ∈ L.groups)
    (hp : p ∈ g) (hp' : p ∈ h) : g = h := by
  by_contra ne
  exact Finset.disjoint_left.mp (L.apart _ hg _ hh ne) hp hp'

private theorem swap_single [DecidableEq P]
    (single : ∀ h ∈ L.groups, ∃! a, a ∈ h ∧ c a = true)
    (hg : g ∈ L.groups) (hp : p ∈ g) (hq : q ∈ g) :
    ∀ h ∈ L.groups, ∃! a, a ∈ h ∧ c (Equiv.swap p q a) = true := by
  intro h hh
  have mem (a) (ha : a ∈ h) : Equiv.swap p q a ∈ h := by
    by_cases h₁ : a = p
    · subst a
      rw [Equiv.swap_apply_left,← group_unique_here hg hh hp ha]
      exact hq
    by_cases h₂ : a = q
    · subst a
      rw [Equiv.swap_apply_right,← group_unique_here hg hh hq ha]
      exact hp
    rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  obtain ⟨a,⟨ha,eq⟩,uniq⟩ := single h hh
  refine ⟨Equiv.swap p q a,⟨mem a ha,by simp [eq]⟩,?_⟩
  rintro t ⟨ht,e⟩
  have u := uniq _ ⟨mem t ht,e⟩
  rw [← u]
  simp

private theorem swap_keep [DecidableEq P] {x y : P}
    {R : P → P → Prop} {d : P ⊕ P → Bool}
    (e : L.turn R d (.inr p) (.inr q))
    (f : L.turn R d (.inr x) (.inr y))
    (hx : ¬L.turn R d (.inr p) (.inr x)) (hy : ¬L.turn R d (.inr p) (.inr y)) :
    d (.inr (Equiv.swap p q x)) = d (.inr x) ∧ d (.inr (Equiv.swap p q y)) = d (.inr y) := by
  have xp : x ≠ p := fun h => hy (h ▸ f)
  have xq : x ≠ q := fun h => hx (h.symm ▸ e)
  have yq : y ≠ q := fun h => hy (h.symm ▸ e)
  have yp : y ≠ p := by
    obtain ⟨h,hh,xx,yy,ne⟩ := f
    rintro rfl
    exact hx ⟨h,hh,yy,xx,ne.symm⟩
  rw [Equiv.swap_apply_of_ne_of_ne xp xq,Equiv.swap_apply_of_ne_of_ne yp yq]
  exact ⟨rfl,rfl⟩

private theorem swap_pivot [DecidableEq P] {x : P} {R : P → P → Prop}
    {d : P ⊕ P → Bool}
    (e : L.turn R d (.inr p) (.inr q)) (f : L.turn R d (.inr p) (.inr x))
    (ne : Sum.inr x ≠ (Sum.inr q : P ⊕ P)) :
    ∃ g ∈ L.groups, x ∈ g ∧ q ∈ g ∧
      d (.inr (Equiv.swap p q x)) ≠ d (.inr (Equiv.swap p q q)) := by
  obtain ⟨g,hg,hp,hq,_⟩ := e
  obtain ⟨h,hh,hp',hx,diff⟩ := f
  have xp : x ≠ p := fun eq => diff (by rw [eq])
  have xq : x ≠ q := fun eq => ne (by rw [eq])
  have eq := group_unique_here hg hh hp hp'
  refine ⟨g,hg,eq.symm ▸ hx,hq,?_⟩
  rw [Equiv.swap_apply_of_ne_of_ne xp xq,Equiv.swap_apply_right]
  exact diff.symm

end Layout

namespace Position
variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {a z : Port n m ⊕ Port n m}

/-- A single switch with the two compatibility properties needed for
`Leg.shorten`. No condition on the number of active centers is used. -/
theorem live_pivot (e : X.turn a z) :
    ∃ A c, ∃ (act : Active X.L X.S X.G X.p A c),
      PairChange X.bits (directions A c) a z ∧
      (∀ u v, X.turn u v → ¬ X.turn a u → ¬ X.turn a v → (X.refresh act).turn u v) ∧
      ∀ u, X.turn a u → u ≠ z → (X.refresh act).turn u z := by
  rcases a with p | p <;> rcases z with q | q
  · change Link X.S X.current X.A p q at e
    refine ⟨Sw X.A p q,X.c,⟨X.now.funds,sw_peak X.now.peak e,X.now.single⟩,
      ⟨sw_first,sw_second e,?_⟩,?_,?_⟩
    · rintro (x | x) hp hq
      · exact sw_other e (fun h => hp (by rw [h])) (fun h => hq (by rw [h]))
      exact rfl
    · rintro (x | x) (y | y) f hx hy
      · exact sw_preserve X.exchange e f hx hy
      · exact False.elim f
      · exact False.elim f
      exact f
    · rintro (x | x) f ne
      · exact sw_pivot e f (fun h => ne (by rw [h]))
      exact False.elim f
  · exact False.elim e
  · exact False.elim e
  obtain ⟨g,hg,hp,hq,diff⟩ := id e
  change X.c p ≠ X.c q at diff
  have opp : ∀ i j : Bool, i ≠ j → j = !i := by decide
  refine ⟨X.A,fun x => X.c (Equiv.swap p q x),
    ⟨X.now.funds,X.now.peak,Layout.swap_single X.now.single hg hp hq⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · change X.c (Equiv.swap p q p) = !(X.c p)
    rw [Equiv.swap_apply_left]
    exact opp _ _ diff
  · change X.c (Equiv.swap p q q) = !(X.c q)
    rw [Equiv.swap_apply_right]
    exact opp _ _ diff.symm
  · rintro (x | x) hx hy
    · exact rfl
    change X.c (Equiv.swap p q x) = X.c x
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (by rw [h])) (fun h => hy (by rw [h]))]
  · rintro (x | x) (y | y) f hx hy
    · exact f
    · exact False.elim f
    · exact False.elim f
    obtain ⟨l,r⟩ := Layout.swap_keep (L := X.L) (R := Link X.S X.current X.A) (d := X.bits)
      (p := p) (q := q) (x := x) (y := y) e f hx hy
    obtain ⟨h,hh,xx,yy,ne⟩ := f
    refine ⟨h,hh,xx,yy,?_⟩
    exact fun eq => ne (l.symm.trans (eq.trans r))
  rintro (x | x) f ne
  · exact False.elim f
  exact Layout.swap_pivot (L := X.L) (R := Link X.S X.current X.A) (d := X.bits)
    (p := p) (q := q) (x := x) e f ne

end Position

namespace PairChange
variable {mate : P → P} (inv : Function.Involutive mate)
  (chg : PairChange b b' p q) (bad : b p ≠ b (mate p)) (good : b q = b (mate q))

include inv chg bad good

theorem resolve : b' p = b' (mate p) := by
  have ne : mate p ≠ p := fun h => bad (by rw [h])
  have sep : mate p ≠ q := by
    intro eq
    rw [← eq,inv p] at good
    exact bad good.symm
  rw [chg.left,chg.elsewhere _ ne sep]
  exact (by decide : ∀ i j : Bool, i ≠ j → (!i) = j) _ _ bad

omit inv bad in
theorem fixed_target {x} (fault : b x ≠ b (mate x)) (off : ¬(x = p ∨ x = mate p)) :
    b' x = b x := by
  have h : x ≠ q := fun e => fault (e.symm ▸ good)
  exact chg.elsewhere _ (fun e => off (.inl e)) h

theorem targets (x : P) :
    (b' x ≠ b' (mate x) ∧ ¬(x = mate q ∨ x = mate (mate q))) ↔
    (b x ≠ b (mate x) ∧ ¬(x = p ∨ x = mate p)) := by
  rw [inv q]
  by_cases hx : x = p ∨ x = mate p
  · have eq := resolve inv chg bad good
    rcases hx with rfl | rfl
    · simp [eq]
    · simp [inv p,eq]
  by_cases hz : x = mate q ∨ x = q
  · rcases hz with rfl | rfl
    · simp [inv q,good]
    · simp [good]
  have np : mate x ≠ p := fun e => hx (.inr ((inv x).symm.trans (congrArg mate e)))
  have nq : mate x ≠ q := fun e => hz (.inl ((inv x).symm.trans (congrArg mate e)))
  rw [chg.elsewhere _ (fun e => hx (.inl e)) (fun e => hz (.inr e)),chg.elsewhere _ np nq,
    and_iff_left hz,and_iff_left hx]

theorem keep (x : P) (ok : b x = b (mate x)) (h : x ≠ q) (h' : x ≠ mate q) :
    b' x = b' (mate x) := by
  by_contra f
  apply ((targets inv chg bad good x).mp ⟨f,?_⟩).1 ok
  rw [inv q]
  exact not_or.mpr ⟨h',h⟩

theorem free (fix : mate q = q) (x : P) :
    b' x ≠ b' (mate x) ↔ b x ≠ b (mate x) ∧ ¬(x = p ∨ x = mate p) := by
  rw [← targets inv chg bad good x, inv q, fix,or_self]
  exact ⟨fun h => ⟨h,fun e => h (by rw [e,fix])⟩,And.left⟩

theorem renewed (ne : mate q ≠ q) : b' (mate q) ≠ b' (mate (mate q)) := by
  have np : mate q ≠ p := by
    intro e
    rw [← e,inv q] at bad
    exact bad good.symm
  rw [inv q,chg.elsewhere _ np ne,chg.right,good]
  simp

end PairChange
end TriangleFree.Search
