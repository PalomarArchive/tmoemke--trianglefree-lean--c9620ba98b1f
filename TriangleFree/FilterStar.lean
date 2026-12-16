-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.FilterBase

@[expose] public section

/-! Inspect one, two or three supplied answers at a time. The triangle
test needs only triples of edges from the supplied two-element sets. -/
namespace TriangleFree.Graph
variable {n m : ℕ} (G : Graph n m) (s : Finset (Fin n × Star m))

def checkSide (side : Star m → Small m) : Bool :=
  (scanAll s fun p =>
    decide (((side p.2).val.card : ℚ) + (bit p.2.2.2.1 + bit p.2.2.2.2.1) = 2) &&
    scanAll (side p.2).val fun i =>
      decide ((G.edge i).1 = p.1 ∨ (G.edge i).2 = p.1)) &&
  (scanAll s fun p => scanAll s fun q =>
    decide (∀ i, (G.edge i).1 = p.1 → (G.edge i).2 = q.1 →
      (i ∈ (side p.2).val ↔ i ∈ (side q.2).val))) &&
  (scanAll s fun p => scanAll s fun q => scanAll s fun r =>
    scanAll (side p.2).val fun i =>
    scanAll (side q.2).val fun j =>
    scanAll (side r.2).val fun k =>
      decide (¬ ((G.edge i).1 = (G.edge j).1 ∧ (G.edge i).2 = (G.edge k).1 ∧
        (G.edge j).2 = (G.edge k).2)))

theorem checkSide_iff (side : Star m → Small m) : G.checkSide s side = true ↔ G.StarSide s side := by
  simp only [checkSide, Bool.and_eq_true, scanAll_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨localOK,pair⟩,triple⟩
    constructor
    · exact fun v a ha => (localOK (v,a) ha).2
    · exact fun v a ha => (localOK (v,a) ha).1
    · exact fun i a b ha hb => pair (_,a) ha (_,b) hb i rfl rfl
    · intro i j k tri v a w b x c ha hb hc hi hj hk
      exact triple (v,a) ha (w,b) hb (x,c) hc i hi j hj k hk tri
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨v,a⟩ ha
      exact ⟨h.tight v a ha, h.incident v a ha⟩
    · rintro ⟨v,a⟩ ha ⟨w,b⟩ hb i (e : _ = v) (f : _ = w)
      subst v w
      exact h.agree i a b ha hb
    · rintro ⟨v,a⟩ ha ⟨w,b⟩ hb ⟨x,c⟩ hc i hi j hj k hk tri
      exact h.avoid i j k tri v a w b x c ha hb hc hi hj hk

def checkStar : Bool :=
  G.checkSide s (fun a => a.1) && G.checkSide s (fun a => a.2.1)

theorem checkStar_iff : G.checkStar s = true ↔ G.starOK s := by
  simp only [checkStar, Bool.and_eq_true, checkSide_iff, starOK]

end TriangleFree.Graph
