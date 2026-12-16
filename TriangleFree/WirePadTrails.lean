-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WirePad

@[expose] public section

namespace TriangleFree.Wiring.Panel
open Finset TriangleFree.Dual
open scoped Classical
variable {w r : ℕ} (h : w ≤ r)
open Trails
variable {E : Type} (f g : E → Fin w) (I : Finset E)

theorem net_on (i : Fin w) :
    net (Fin.castLE h ∘ f) (Fin.castLE h ∘ g) I {Fin.castLE h i} = net f g I {i} := by
  simp [net,below,Fin.ext_iff]

theorem net_off {j : Fin r} (hj : w ≤ j.val) :
    net (Fin.castLE h ∘ f) (Fin.castLE h ∘ g) I {j} = 0 := by
  have ne (i : Fin w) : Fin.castLE h i ≠ j := by
    rintro rfl
    exact i.isLt.not_ge hj
  simp [net,below,ne]

theorem realizes_pad {X Y : Word w} (a : Realizes f g I X Y) :
    Realizes (Fin.castLE h ∘ f) (Fin.castLE h ∘ g) I (pad h X) (pad h Y) := by
  intro j
  by_cases hj : j.val < w
  · let i : Fin w := ⟨j.val,hj⟩
    change parity {Fin.castLE h i} _ - parity {Fin.castLE h i} _ =
      (net _ _ I {Fin.castLE h i} : ZMod 2)
    rw [net_on]
    simpa only [parity,sum_singleton,pad_on] using a i
  rw [net_off h f g I (le_of_not_gt hj),parity,parity,sum_singleton,sum_singleton,
    pad_off h _ j (le_of_not_gt hj),pad_off h _ j (le_of_not_gt hj),sub_self,Int.cast_zero]

/-- Forgetting all padded tests leaves a valid grouping for the empty
family. The payment hypothesis already holds for every such grouping. -/
theorem pays_pad [DecidableEq E] {S : Finset (Word w)} {F : Word w → ℚ} {X : Word w}
    {c : ℚ} (a : Pays f g I S X F c) :
    Pays (Fin.castLE h ∘ f) (Fin.castLE h ∘ g) I (S.image (pad h)) (pad h X) (F ∘ trim h) c := by
  intro L _ B b
  have groups : Groups f g I ∅ B := by
    refine ⟨b.cover,b.separate,?_,by simp⟩
    intro J hj
    have q := b.blocks J hj
    exact ⟨q.nonempty,fun _ ha _ hb eq => q.sources ha hb (congrArg (Fin.castLE h) eq),
      fun _ ha _ hb eq => q.targets ha hb (congrArg (Fin.castLE h) eq),by simp⟩
  obtain ⟨Z,hZ,sum⟩ := a ∅ (by simp [Compatible]) B groups
  refine ⟨fun J => pad h (Z J),fun J hj => ?_,?_⟩
  · exact ⟨mem_image_of_mem _ (hZ J hj).1,realizes_pad h f g J (hZ J hj).2⟩
  simpa only [Function.comp_apply,trim_pad] using sum

end TriangleFree.Wiring.Panel
