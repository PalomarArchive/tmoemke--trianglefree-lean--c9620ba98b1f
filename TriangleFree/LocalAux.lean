-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalShuffle
public import TriangleFree.LocalFlexBase

@[expose] public section

/-! Elementary facts about path names and the bonuses paid above an exposed site. -/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {m : ℕ} {t : GateTrack m} {p q : GateKey m} {s : ParitySite m}

theorem GateTrack.push_has : (t.push s p).Has q ↔ q = p ∨ t.Has q := by
  constructor
  · rintro ⟨i,z,⟨_,eq,_⟩|⟨j,w,ok,_⟩⟩
    · exact .inl eq
    exact .inr ⟨_,_,ok⟩
  rintro (rfl | ⟨i,z,ok⟩)
  · exact ⟨_,_,.inl ⟨rfl,rfl,rfl⟩⟩
  exact ⟨_,_,.inr ⟨_,_,ok,rfl,rfl⟩⟩

def Gain (h : Word m → ℝ) (Y : Word m) :=
  ∀ X U V, (∀ j, xor (U j) (V j) = xor (X j) (Y j)) → h X + h Y ≤ h U + h V

end TriangleFree.Search.Position
