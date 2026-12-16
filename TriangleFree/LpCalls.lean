-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LpCost
public import TriangleFree.DigitsFactor
public import TriangleFree.CountedScan

@[expose] public section

namespace TriangleFree

namespace Lp

/-- A common bound for the dense rational payload of one LP call,
including a zero test for the degree-adjusted objective. -/
def payload (n m d r k B : ℕ) :=
  entryCount (m+d) (r+(m+n)+2+(2+2*m)) * (3+k.log2 + 2 * (B + m.log2 + 4))

theorem entryCount_mono {p q r s : ℕ} (a : p ≤ q) (b : r ≤ s) :
    entryCount p r ≤ entryCount q s :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul b a) b) a

theorem payload_mono {n m d d' r r' k B : ℕ} (hd : d ≤ d') (hr : r ≤ r') :
    payload n m d r k B ≤ payload n m d' r' k B :=
  Nat.mul_le_mul_right _ (entryCount_mono (Nat.add_le_add_left hd m)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hr _) _) _))

end Lp

namespace Graph
open Lp Counted
variable {n m d r k : ℕ} (G : Graph n m) {solve : Solver m}

def callCost (L : Word m → Lift m d r) (w : Vec m) : Call m → ℕ
  | .sectionLP M => (G.normalLP M (L M) w).bitCost
  | .faceLP M v Z => (G.faceLP M (L M) w v Z).bitCost

/-- A bound for the particular request in the execution log. The
right-hand side in the second kind of LP is the reported optimum at
the same incumbent, so its size is controlled by a word difference. -/
theorem call_bits_of (L : Word m → Lift m d r) (w : Vec m) (B : ℕ)
    (_hk : 0 < k)
    (small : ∀ M ∈ G.family, (∀ i j, SmallEntry k ((L M).edgeRow i j)) ∧
      ∀ i j, SmallEntry k ((L M).auxRow i j))
    (hw : ∀ i, ratBits (w i) ≤ 3+k.log2 + 2 * (B + m.log2 + 4))
    (hv : ∀ M ∈ G.family, ∀ v ask, solve M = some (v,ask) →
      ratBits v ≤ 3+k.log2 + 2 * (B + m.log2 + 4))
    (c : Call m) (hc : c.Legal G.family solve) :
    G.callCost L w c ≤ payload n m d r k B := by
  have bound : 3 + k.log2 ≤ 3+k.log2 + 2 * (B + m.log2 + 4) := by omega
  cases c with
  | sectionLP M =>
    obtain ⟨he,ha⟩ := small M hc
    exact (G.normalLP_bits M (L M) w bound he ha hw).trans (Nat.mul_le_mul_right _
      (entryCount_mono le_rfl (Nat.le_add_right ..)))
  | faceLP M v Z =>
    obtain ⟨hm,_,ask,h⟩ := hc
    obtain ⟨he,ha⟩ := small M hm
    exact G.faceLP_bits M (L M) w v Z bound he ha hw (hv M hm v ask h)

theorem call_bits (L : Word m → Lift m d r) (w : Vec m) (hk : 0 < k)
    (small : ∀ M ∈ G.family, (∀ i j, SmallEntry k ((L M).edgeRow i j)) ∧
      ∀ i j, SmallEntry k ((L M).auxRow i j))
    (ok : Valid G.family w solve) (c : Call m) (hc : c.Legal G.family solve) :
    G.callCost L w c ≤ payload n m d r k (weightBits w) := by
  refine G.call_bits_of L w _ hk small ?_ ?_ c hc
  · intro i
    have le : ratBits (w i) ≤ weightBits w := by
      rw [weightBits_eq_sum]
      exact Finset.single_le_sum (f := fun j => ratBits (w j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    omega
  intro M hm v ask h
  obtain ⟨K,hx,hr⟩ := ok M hm
  rw [h] at hr
  have le := (reply_bits hx hr).bound
  omega

theorem factor_call_bits (L : Word m → Lift m d r) (w : Vec m) (hk : 0 < k)
    (small : ∀ M ∈ G.family, (∀ i j, SmallEntry k ((L M).edgeRow i j)) ∧
      ∀ i j, SmallEntry k ((L M).auxRow i j))
    (ok : Valid G.family (G.factorWeights w) solve) (c : Call m) (hc : c.Legal G.family solve) :
    G.callCost L (G.factorWeights w) c ≤ payload n m d r k (weightBits w) := by
  refine G.call_bits_of L _ _ hk small ?_ ?_ c hc
  · intro i
    have le := (G.factorWeights_bits w i).bound
    omega
  intro M hm v ask h
  obtain ⟨K,hx,hr⟩ := ok M hm
  rw [h] at hr
  have le := (G.factor_reply_bits hx hr).bound
  omega

end Graph

end TriangleFree
