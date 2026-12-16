-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReadOutcome

@[expose] public section

/-! Masked even-parity gates and degree-two gates allow arbitrary padding.
They have exchange for all affine prices on their occupied positions. -/
namespace TriangleFree.Wiring
open Finset
open scoped Classical
variable {r : ℕ} (ok : Fin r → Prop)

noncomputable def evenWords (ok : Fin r → Prop) : Finset (Word r) :=
  univ.filter fun X => (∀ i, X i = true → ok i) ∧ Even (∑ i, (X i).toNat)

theorem mem_evenWords (X : Word r) :
    X ∈ evenWords ok ↔ (∀ i, X i = true → ok i) ∧ Even (∑ i, (X i).toNat) := by
  simp only [evenWords,mem_filter,mem_univ,true_and]

theorem even_flip {X : Word r} (hx : X ∈ evenWords ok) {i j : Fin r}
    (ne : i ≠ j) (hi : ok i) (hj : ok j) : flip X i j ∈ evenWords ok := by
  obtain ⟨allowed,parity⟩ := (mem_evenWords ok X).mp hx
  apply (mem_evenWords ok _).mpr
  constructor
  · intro l hl
    by_cases h : l = i
    · exact h.symm ▸ hi
    by_cases g : l = j
    · exact g.symm ▸ hj
    exact allowed l (by simpa [flip,h,g] using hl)
  have mem : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have rest : (∑ k ∈ (univ.erase i).erase j, (flip X i j k).toNat) =
      ∑ k ∈ (univ.erase i).erase j, (X k).toNat := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨kj,h⟩ := mem_erase.mp hk
    simp [flip,kj,(mem_erase.mp h).1]
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ mem,Nat.even_iff] at parity ⊢
  rw [rest]
  simp only [flip,eq_self,or_true,true_or,↓reduceIte]
  cases a : X i <;> cases b : X j <;> simp only [a,b,Bool.not_false,Bool.not_true,
    Bool.toNat_true,Bool.toNat_false] at parity ⊢ <;> omega

theorem even_exchange (w : Vec r) : Exchange (evenWords ok) (value w) := by
  intro X hx Y hy i di
  obtain ⟨ax,ex⟩ := (mem_evenWords ok _).mp hx
  obtain ⟨ay,ey⟩ := (mem_evenWords ok _).mp hy
  have allowed (l : Fin r) (d : X l ≠ Y l) : ok l := by
    by_cases a : X l = true
    · exact ax l a
    exact ay l (by cases b : Y l <;> simp_all)
  have other : ∃ j, j ≠ i ∧ X j ≠ Y j := by
    by_contra! h
    have same : (∑ k ∈ univ.erase i, (X k).toNat) =
        ∑ k ∈ univ.erase i, (Y k).toNat :=
      sum_congr rfl fun k hk => congrArg Bool.toNat (h k (mem_erase.mp hk).1)
    rw [← sum_erase_add _ _ (mem_univ i),Nat.even_iff] at ex ey
    rw [same] at ex
    cases a : X i <;> cases b : Y i <;>
      simp only [a,b,Bool.toNat_true,Bool.toNat_false] at di ex ey <;> first | contradiction | omega
  obtain ⟨j,ne,dj⟩ := other
  exact ⟨j,ne,dj,even_flip ok hx ne.symm (allowed _ di) (allowed _ dj),
    even_flip ok hy ne.symm (allowed _ di) (allowed _ dj),
    (Dual.flip_preserves_value w di dj).le⟩

noncomputable def twoWords (ok : Fin r → Prop) : Finset (Word r) :=
  univ.filter fun X => Dual.TwoBits ok X

theorem mem_twoWords (X : Word r) : X ∈ twoWords ok ↔ Dual.TwoBits ok X := by
  simp only [twoWords,mem_filter,mem_univ,true_and]

theorem two_iff (X : Word r) :
    X ∈ twoWords ok ↔ (∀ i, X i = true → ok i) ∧ (∑ i, bit (X i)) = 2 :=
  mem_twoWords ok X

theorem two_exchange (w : Vec r) : Exchange (twoWords ok) (value w) :=
  Dual.two_exchange (mem_twoWords ok) w

end TriangleFree.Wiring
