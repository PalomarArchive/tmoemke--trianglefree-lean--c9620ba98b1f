-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpBits

@[expose] public section

namespace TriangleFree

namespace Graph
open Lp
variable {n m d r b k : ℕ} (G : Graph n m)

/-- The homogeneous blocks contain only small integers. Sign and
normalization rows add at most three bits per entry. -/
theorem normalRows_bound (M : Word m) (L : Lift m d r)
    (hk : 3 + k.log2 ≤ b) (he : ∀ i j, SmallEntry k (L.edgeRow i j))
    (ha : ∀ i j, SmallEntry k (L.auxRow i j)) : RowBits (G.normalRows M L) b := by
  have hb : 3 ≤ b := by omega
  have h1 : 3 + (1 : ℕ).log2 ≤ b := by simpa [Nat.log2_def] using hb
  apply RowBits.append
  · apply RowBits.append
    · intro i
      exact ⟨VecBits.append (fun j => (he i j).ratBits_le.trans hk)
        (fun j => (ha i j).ratBits_le.trans hk),zero_bits hb⟩
    intro i
    exact ⟨VecBits.append (fun j => (G.elementary_entries M _ j).ratBits_le.trans h1)
      (VecBits.zero d hb),zero_bits hb⟩
  exact RowBits.equality (VecBits.append (fun j => (SmallEntry.sign_bit M j).ratBits_le.trans h1)
    (VecBits.zero d hb)) (one_bits hb)

theorem zeroRow_bound (d : ℕ) (Z : Finset (Fin m)) (hb : 3 ≤ b) (i : Fin m) :
    VecBits (zeroRow d Z i) b := by
  apply VecBits.append _ (VecBits.zero d hb)
  intro j
  split
  · unfold lower
    split
    · exact (neg_bits 1).le.trans (one_bits hb)
    exact zero_bits hb
  exact zero_bits hb

theorem normalLP_bound (M : Word m) (L : Lift m d r) (w : Vec m)
    (hk : 3 + k.log2 ≤ b) (he : ∀ i j, SmallEntry k (L.edgeRow i j))
    (ha : ∀ i j, SmallEntry k (L.auxRow i j)) (hw : ∀ i, ratBits (w i) ≤ b) :
    (G.normalLP M L w).BitBound b :=
  BitBound.ofRows (G.normalRows_bound M L hk he ha) (VecBits.append hw (VecBits.zero d (by omega)))

theorem faceLP_bound (M : Word m) (L : Lift m d r) (w : Vec m) (v : ℚ) (Z : Finset (Fin m))
    (hk : 3 + k.log2 ≤ b) (he : ∀ i j, SmallEntry k (L.edgeRow i j))
    (ha : ∀ i j, SmallEntry k (L.auxRow i j)) (hw : ∀ i, ratBits (w i) ≤ b)
    (hv : ratBits v ≤ b) : (G.faceLP M L w v Z).BitBound b := by
  have hb : 3 ≤ b := by omega
  exact BitBound.ofRows ((G.normalRows_bound M L hk he ha).append
    ((RowBits.equality (VecBits.append hw (VecBits.zero d hb)) hv).append
      (RowBits.zeros (zeroRow_bound d Z hb) hb))) (VecBits.zero _ hb)

theorem normalLP_bits (M : Word m) (L : Lift m d r) (w : Vec m)
    (hk : 3 + k.log2 ≤ b) (he : ∀ i j, SmallEntry k (L.edgeRow i j))
    (ha : ∀ i j, SmallEntry k (L.auxRow i j)) (hw : ∀ i, ratBits (w i) ≤ b) :
    (G.normalLP M L w).bitCost ≤ entryCount (m+d) (r+(m+n)+2) * b :=
  (G.normalLP_bound M L w hk he ha hw).cost

theorem faceLP_bits (M : Word m) (L : Lift m d r) (w : Vec m) (v : ℚ) (Z : Finset (Fin m))
    (hk : 3 + k.log2 ≤ b) (he : ∀ i j, SmallEntry k (L.edgeRow i j))
    (ha : ∀ i j, SmallEntry k (L.auxRow i j)) (hw : ∀ i, ratBits (w i) ≤ b)
    (hv : ratBits v ≤ b) :
    (G.faceLP M L w v Z).bitCost ≤ entryCount (m+d) (r+(m+n)+2+(2+2*m)) * b :=
  (G.faceLP_bound M L w v Z hk he ha hw hv).cost

end Graph

end TriangleFree
