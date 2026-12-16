-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.SignIndex

@[expose] public section

/-!
Test the orientation on one or two queried stars. The same eight tags per
answer suffice for arbitrary signs supported by the union of the two words.
-/
namespace TriangleFree.Graph
open DoubleWord Finset

variable {n m : ℕ} (G : Graph n m) {M N : DoubleWord n m}

def readSign (M : DoubleWord n m) (v : Fin n) (a : Star m) (b : Bool) (i : Fin (m + 2)) : ℤ :=
  getLabel (present (fun c => G.slots M c v) ∪ present (starSlots a)) a.2.2.2.2 (b,i)

theorem label_support (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N)
    (z : Signals n m)
    (range : ∀ b v i, z b v i = 0 ∨ z b v i = 1 ∨ z b v i = -1)
    (off : ∀ b v i, G.slots M b v i = false → G.slots N b v i = false → z b v i = 0) :
    ∃ tags, ∀ b v i, G.readSign M v (G.encodeStar hN tags v) b i = z b v i := by
  let supp v := present (fun b => G.slots M b v) ∪ present (fun b => G.slots N b v)
  have size (v : Fin n) : (supp v).card ≤ 8 :=
    (card_union_le _ _).trans (by rw [G.present_four hM, G.present_four hN])
  have zero (v : Fin n) (p : Place m) (h : p ∉ supp v) : z p.1 v p.2 = 0 := by
    simp [supp] at h
    exact off _ _ _ h.1 h.2
  choose tags ht using fun v => encodeLabels (supp v) (size v)
    (fun p => z p.1 v p.2) (fun p => range p.1 v p.2) (zero v)
  refine ⟨tags,?_⟩
  intro b v i
  have eq : starSlots (G.encodeStar hN tags v) = fun c => G.slots N c v :=
    funext (G.starSlots_encode hN tags v)
  rw [readSign,eq]
  exact ht v (b,i)

theorem label_signals (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N)
    {z : Signals n m} (hz : G.incSign M N z) :
    ∃ tags, ∀ b v i, G.readSign M v (G.encodeStar hN tags v) b i = z b v i := by
  refine G.label_support hM hN z ?_ (fun b v i h k => hz.off b v i (h.trans k.symm))
  intro b v i
  exact (eq_or_ne (G.slots M b v i) (G.slots N b v i)).imp (hz.off b v i) (hz.active b v i)

structure signOK (M : DoubleWord n m) (s : Finset (Fin n × Star m)) : Prop where
  active : ∀ v a, (v,a) ∈ s → ∀ b i, G.slots M b v i ≠ starSlots a b i →
    G.readSign M v a b i = 1 ∨ G.readSign M v a b i = -1
  off : ∀ v a, (v,a) ∈ s → ∀ b i, G.slots M b v i = starSlots a b i →
    G.readSign M v a b i = 0
  ordinary : ∀ b i a c, ((G.edge i).1,a) ∈ s → ((G.edge i).2,c) ∈ s →
    G.readSign M (G.edge i).1 a b (Fin.castAdd 2 i) =
      -G.readSign M (G.edge i).2 c b (Fin.castAdd 2 i)
  slack : ∀ v a, (v,a) ∈ s → ∀ t,
    G.readSign M v a false (Fin.natAdd m t) = -G.readSign M v a true (Fin.natAdd m t)
  balance : ∀ v a, (v,a) ∈ s → ∀ b, ∑ i, G.readSign M v a b i = 0

theorem signOK_encode (hM : G.DoubleFeasible M) (hN : G.DoubleFeasible N) :
    ∃ tags, ∀ s, (∀ v a, (v,a) ∈ s → G.encodeStar hN tags v = a) → G.signOK M s := by
  obtain ⟨z,hz⟩ := G.incSign_exists hM hN
  obtain ⟨tags,decode⟩ := G.label_signals hM hN hz
  refine ⟨tags,?_⟩
  intro s agree
  constructor
  · intro v a ha b i
    rw [← agree v a ha, G.starSlots_encode, decode]
    exact hz.active b v i
  · intro v a ha b i
    rw [← agree v a ha, G.starSlots_encode, decode]
    exact hz.off b v i
  · intro b i a c ha hc
    rw [← agree _ a ha, ← agree _ c hc, decode, decode]
    exact hz.ordinary b i
  · intro v a ha t
    rw [← agree v a ha, decode, decode]
    exact hz.slack v t
  · intro v a ha b
    simp only [← agree v a ha,decode]
    exact hz.balance b v

end TriangleFree.Graph
