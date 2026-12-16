-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FilterBase
public import TriangleFree.SignStar

@[expose] public section

/-! Inspect the signed incidences at each answer, then compare the
ordinary signs at pairs of answers. -/
namespace TriangleFree.Graph
variable {n m : ℕ} (G : Graph n m) (M : DoubleWord n m) (s : Finset (Fin n × Star m))

set_option synthInstance.maxSize 512 in
def checkSign : Bool :=
  (scanAll s fun p =>
    decide ((∀ b i, G.slots M b p.1 i ≠ starSlots p.2 b i →
      G.readSign M p.1 p.2 b i = 1 ∨ G.readSign M p.1 p.2 b i = -1) ∧
     (∀ b i, G.slots M b p.1 i = starSlots p.2 b i → G.readSign M p.1 p.2 b i = 0) ∧
     (∀ t, G.readSign M p.1 p.2 false (Fin.natAdd m t) =
       -G.readSign M p.1 p.2 true (Fin.natAdd m t)) ∧
     (∀ b, ∑ i, G.readSign M p.1 p.2 b i = 0))) &&
  (scanAll s fun p => scanAll s fun q =>
    decide (∀ b i, (G.edge i).1 = p.1 → (G.edge i).2 = q.1 →
      G.readSign M p.1 p.2 b (Fin.castAdd 2 i) = -G.readSign M q.1 q.2 b (Fin.castAdd 2 i)))

theorem checkSign_iff : G.checkSign M s = true ↔ G.signOK M s := by
  simp only [checkSign, Bool.and_eq_true, scanAll_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨single,pair⟩
    exact ⟨fun v a ha => (single (v,a) ha).1,
      fun v a ha => (single (v,a) ha).2.1,
      fun b i a c ha hc => pair (_,a) ha (_,c) hc b i rfl rfl,
      fun v a ha => (single (v,a) ha).2.2.1,
      fun v a ha => (single (v,a) ha).2.2.2⟩
  · intro h
    constructor
    · rintro ⟨v,a⟩ ha
      exact ⟨h.active v a ha, h.off v a ha, h.slack v a ha, h.balance v a ha⟩
    · rintro ⟨v,a⟩ ha ⟨w,c⟩ hc b i (e : _ = v) (f : _ = w)
      subst v w
      exact h.ordinary b i a c ha hc

end TriangleFree.Graph
