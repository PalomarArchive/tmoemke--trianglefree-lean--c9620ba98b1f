-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePanel

@[expose] public section

/-! Padding local words by zeros preserves their exchange property and
the score on every feasible assignment. -/
namespace TriangleFree.Wiring.Panel
open Finset
open scoped Classical
variable {w r : ℕ} (h : w ≤ r)

def pad (_h : w ≤ r) (X : Word w) : Word r := fun j =>
  if hj : j.val < w then X ⟨j.val,hj⟩ else false

def trim (Y : Word r) : Word w := fun i => Y (Fin.castLE h i)

theorem pad_on (X : Word w) (i : Fin w) : pad h X (Fin.castLE h i) = X i := by
  simp [pad,i.isLt]

theorem pad_off (X : Word w) (j : Fin r) (hj : w ≤ j.val) : pad h X j = false := by
  simp [pad,not_lt.mpr hj]

theorem trim_pad (X : Word w) : trim h (pad h X) = X :=
  funext (pad_on h X)

theorem pad_flip (X : Word w) (i j : Fin w) :
    flip (pad h X) (Fin.castLE h i) (Fin.castLE h j) = pad h (flip X i j) := by
  funext k
  by_cases hk : k.val < w
  · let l : Fin w := ⟨k.val,hk⟩
    change flip (pad h X) (Fin.castLE h i) (Fin.castLE h j) (Fin.castLE h l) =
      pad h (flip X i j) (Fin.castLE h l)
    rw [pad_on]
    simp only [flip,pad_on,Fin.ext_iff,Fin.val_castLE]
  have ne (l : Fin w) : k ≠ Fin.castLE h l := fun e => hk (e.symm ▸ l.isLt)
  simp only [flip,ne,false_or,↓reduceIte,pad_off h _ _ (not_lt.mp hk)]

theorem exchange_pad {S : Finset (Word w)} {F : Word w → ℚ} (ex : Exchange S F) :
    Exchange (S.image (pad h)) (fun Y => F (trim h Y)) := by
  intro X hx Y hy k d
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
  have hk : k.val < w := by
    by_contra fail
    exact d ((pad_off h A k (le_of_not_gt fail)).trans (pad_off h B k (le_of_not_gt fail)).symm)
  let i : Fin w := ⟨k.val,hk⟩
  have di : A i ≠ B i := by
    rw [← pad_on h A i,← pad_on h B i]
    exact d
  obtain ⟨j,ne,dj,ea,eb,le⟩ := ex A ha B hb i di
  change ExchangeAt _ _ _ _ (Fin.castLE h i)
  refine ⟨Fin.castLE h j,fun eq => ne (Fin.ext (congrArg (fun q : Fin r => q.val) eq)),?_,?_,?_,?_⟩
  · rwa [pad_on,pad_on]
  · rw [pad_flip]
    exact mem_image_of_mem _ ea
  · rw [pad_flip]
    exact mem_image_of_mem _ eb
  · simpa only [pad_flip,trim_pad] using le

end TriangleFree.Wiring.Panel
