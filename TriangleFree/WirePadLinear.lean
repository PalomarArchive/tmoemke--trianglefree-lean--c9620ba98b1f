-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePad

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual
open scoped Classical
variable {w r : ℕ} (h : w ≤ r)

def stretch (_h : w ≤ r) (p : Vec w) : Vec r := fun j =>
  if hj : j.val < w then p ⟨j.val,hj⟩ else 0

def allow (_h : w ≤ r) (ok : Fin w → Prop) (j : Fin r) : Prop :=
  ∃ i, Fin.castLE _h i = j ∧ ok i

theorem stretch_on (p : Vec w) (i : Fin w) : stretch h p (Fin.castLE h i) = p i := by
  simp [stretch,i.isLt]

theorem stretch_off (p : Vec w) {j : Fin r} (hj : w ≤ j.val) : stretch h p j = 0 := by
  simp [stretch,not_lt.mpr hj]

theorem sum_trim (f : Vec r) (zero : ∀ j, w ≤ j.val → f j = 0) :
    ∑ j, f j = ∑ i, f (Fin.castLE h i) := by
  have inj : Function.Injective (Fin.castLE h) :=
    fun _ _ e => Fin.ext (congrArg (fun q : Fin r => q.val) e)
  rw [← sum_image inj.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  apply zero
  by_contra! hlt
  exact hj (mem_image.mpr ⟨⟨j.val,hlt⟩,mem_univ _,rfl⟩)

theorem value_stretch (p : Vec w) (X : Word r) :
    value (stretch h p) X = value p (trim h X) := by
  rw [value,sum_trim h _ (fun j hj => by rw [stretch_off h _ hj,zero_mul]),value]
  simp only [stretch_on,trim]

theorem two_padded {S : Finset (Word w)} {ok : Fin w → Prop}
    (dom : ∀ X, X ∈ S ↔ TwoBits ok X) (Y : Word r) :
    Y ∈ S.image (pad h) ↔ TwoBits (allow h ok) Y := by
  constructor
  · intro mem
    obtain ⟨X,hX,rfl⟩ := mem_image.mp mem
    obtain ⟨good,count⟩ := (dom X).mp hX
    constructor
    · intro j hj
      by_cases hjw : j.val < w
      · let i : Fin w := ⟨j.val,hjw⟩
        refine ⟨i,rfl,good i ?_⟩
        rw [← pad_on h X i]
        exact hj
      rw [pad_off h _ _ (le_of_not_gt hjw)] at hj
      contradiction
    rw [sum_trim h _ (fun j hj => by simp [pad_off h X j hj,bit])]
    simpa only [pad_on] using count
  · rintro ⟨good,count⟩
    have off (j : Fin r) (hj : w ≤ j.val) : Y j = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨i,rfl,_⟩ := good j yes
      exact i.isLt.not_ge hj
    refine mem_image.mpr ⟨trim h Y,(dom _).mpr ⟨?_,?_⟩,?_⟩
    · intro i hi
      obtain ⟨a,eq,ha⟩ := good _ hi
      have ai : a = i := Fin.ext (congrArg (fun q : Fin r => q.val) eq)
      exact ai ▸ ha
    · rw [sum_trim h _ (fun j hj => by simp [off j hj,bit])] at count
      exact count
    funext j
    by_cases hj : j.val < w
    · exact pad_on h (trim h Y) ⟨j.val,hj⟩
    rw [pad_off h _ _ (le_of_not_gt hj), off _ (le_of_not_gt hj)]

end TriangleFree.Wiring.Panel
