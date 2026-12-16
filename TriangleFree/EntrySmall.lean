-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Graph
public import TriangleFree.QueryRows

@[expose] public section

namespace TriangleFree
open Finset
variable {n m k : ℕ}

def SmallEntry (k : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = x ∧ |z| ≤ k

namespace SmallEntry
variable {x : ℚ} {t : ℕ}

theorem mono (h : SmallEntry k x) (le : k ≤ t) : SmallEntry t x := by
  obtain ⟨z,eq,hz⟩ := h
  exact ⟨z,eq,hz.trans (Int.ofNat_le.mpr le)⟩

theorem zero (k : ℕ) : SmallEntry k 0 := ⟨0,by simp⟩
theorem one (hk : 0 < k) : SmallEntry k 1 := ⟨1,by simp; omega⟩

theorem neg (h : SmallEntry k x) : SmallEntry k (-x) := by
  obtain ⟨z,eq,hz⟩ := h
  exact ⟨-z,by rw [Int.cast_neg,eq],by rw [abs_neg]; exact hz⟩

theorem sign_bit (M : Word m) (i : Fin m) : SmallEntry 1 (sign M i) := by
  unfold sign
  split
  · exact (one (by decide : 0 < 1)).neg
  exact one (by decide)

theorem indicator (hk : 0 < k) (p : Prop) [Decidable p] :
    SmallEntry k (if p then 1 else 0) := by
  split
  · exact one hk
  exact zero _

end SmallEntry

namespace Graph
variable (G : Graph n m)

/-- Tight nonnegativity and degree rows. Inactive rows are identically
zero so the row indices do not depend on the incumbent. -/
def elementary (M : Word m) : Fin m ⊕ Fin n → Vec m
  | .inl i => if M i = false then lower i else 0
  | .inr v => if G.degree M v = 2 then G.incidence v else 0

theorem elementary_iff (M : Word m) (y : Vec m) :
    (∀ i, dot (G.elementary M i) y ≤ 0) ↔ G.Local M y := by
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [elementary,hi,dot_lower] using h (.inl i),
      fun v hv => by simpa [elementary,hv] using h (.inr v)⟩
  rintro h (i|v)
  · by_cases hi : M i = false
    · simpa [elementary,hi,dot_lower] using h.1 i hi
    simp [elementary,hi]
  by_cases hv : G.degree M v = 2
  · simpa [elementary,hv] using h.2 v hv
  simp [elementary,hv]

theorem elementary_entries (M : Word m) (i : Fin m ⊕ Fin n) (j : Fin m) :
    SmallEntry 1 (G.elementary M i j) := by
  rcases i with e|v
  · rw [elementary]
    split
    · unfold lower
      split
      · exact (SmallEntry.one (by decide : 0 < 1)).neg
      exact SmallEntry.zero _
    exact SmallEntry.zero _
  rw [elementary]
  split
  · exact SmallEntry.indicator (by decide) _
  exact SmallEntry.zero _

end Graph

end TriangleFree
