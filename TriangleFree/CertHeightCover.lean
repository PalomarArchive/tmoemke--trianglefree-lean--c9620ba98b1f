-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertBatchLower
public import TriangleFree.HeightOrderRow

@[expose] public section

/-!
Absorbing a group includes each old test in a test of the new row.
A visited mark becomes part of a union and any other mark of the
group keeps its label. Distinct live groups have disjoint tests.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open Position (Below)
open scoped Classical

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {T : X.L.Round k} {r : Port n m} {g h : Finset (Port n m)}

def Covers (c p : Row n m) : Prop :=
  ∀ x ∈ c, ∃ y ∈ p, x.1 = y.1 ∧ x.2.1 ⊆ y.2.1

theorem Covers.trans {a b c : Row n m} (ab : Covers a b) (bc : Covers b c) : Covers a c := by
  intro x hx
  obtain ⟨y,hy,xy,sub⟩ := ab x hx
  obtain ⟨z,hz,yz,sub'⟩ := bc y hy
  exact ⟨z,hz,xy.trans yz,sub.trans sub'⟩

theorem Step.covers (step : X.Step T Y r) (active : g ∈ X.L.groups)
    (used : g ∉ T.untouched) :
    Covers (g.image X.B.frame.lab) (T.newRow X.B X.A X.c) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  let E := X.B.frame
  by_cases off : T.away p
  · obtain ⟨i,hi⟩ : ∃ i, T.visit i = some g := by
      by_contra no
      exact used (T.mem_untouched.mpr ⟨active,not_exists.mp no⟩)
    have mem : p ∈ T.fresh := by
      simp only [Layout.Round.fresh, Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [T.group_center hi]
      exact Finset.mem_filter.mpr ⟨hp,off⟩
    refine ⟨T.renew E.lab X.bits p, Finset.mem_image_of_mem _ mem, ?_⟩
    rw [T.renew_away E.lab X.bits off]
    exact ⟨rfl,Finset.Subset.refl _⟩
  obtain ⟨i,hi⟩ := not_forall.mp off
  cases v : T.visit i with
  | some f =>
    obtain ⟨_,_,_,_,_,l,r⟩ := T.center i f v
    simp [l,r] at hi
  | none =>
    obtain ⟨u,w,hl,hr⟩ := T.real i v
    refine ⟨T.renew E.lab X.bits u, Finset.mem_image_of_mem _ (T.fresh_of_left hl), ?_⟩
    rw [T.renew_left E.lab X.bits hl,Layout.Round.merged,hl,hr]
    have same := (E.gate u (T.live_left hl)).trans
      ((step.allowed.gate i u w hl hr).trans (E.gate w (T.live_right hr)).symm)
    have slot : p = u ∨ p = w := by
      by_contra no
      exact hi ⟨fun h => no (.inl (Sum.inl.inj (h.trans hl))),
        fun h => no (.inr (Sum.inl.inj (h.trans hr)))⟩
    rcases slot with rfl | rfl
    · exact ⟨rfl,Finset.subset_union_left⟩
    exact ⟨same.symm,Finset.subset_union_right⟩

theorem no_below_other (hg : g ∈ X.L.groups) (hh : h ∈ X.L.groups) (ne : g ≠ h)
    {c : Row n m} (cov : Covers c (g.image X.B.frame.lab)) :
    ¬ Below c (h.image X.B.frame.lab) := by
  rintro ⟨x,hx,y,hy,gate,⟨i,hi⟩,proper⟩
  obtain ⟨z,hz,same,sub⟩ := cov x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  have pl := X.L.live_mark hg hp
  have ql := X.L.live_mark hh hq
  have diff : X.B.frame.lab p ≠ X.B.frame.lab q := fun eq =>
    Finset.disjoint_left.mp (X.L.apart _ hg _ hh ne) hp
      (X.B.frame.inj p q pl ql eq ▸ hq)
  have dj := X.B.frame.hist.valid.2.separate _ (X.B.frame.mem p pl)
    _ (X.B.frame.mem q ql) diff (same.symm.trans gate)
  exact Finset.disjoint_left.mp dj (sub hi) (proper.1 hi)

end TriangleFree.Search.Cut
