-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertHeightCover
public import TriangleFree.CertHeightFee

@[expose] public section

/-!
For a row absorbed into its immediate parent, every subsequent row
containing a strict enlargement of a child test also strictly enlarges
some parent test. Track the live group containing all of the parent
tests. A new group either misses this representative or absorbs it.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open Position (GateKey Below ancestors mem_ancestors)

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z : Cut W D K} {π : Fin n → Finset (GateKey m)}
    {T : X.L.Round k} {r : Port n m} {g : Finset (Port n m)} {c p b : Row n m}

theorem Covers.below (cov : Covers p b) (h : Below c p) : Below c b := by
  obtain ⟨x,hx,y,hy,gate,ne,sub,strict⟩ := h
  obtain ⟨z,hz,same,yz⟩ := cov y hy
  exact ⟨x,hx,z,hz,gate.trans same,ne,sub.trans yz,fun rev => strict (yz.trans rev)⟩

private theorem Step.extend_cover (step : X.Step T Y r) (hg : g ∈ X.L.groups)
    (cp : Covers c p) (below : Below c p) (old : p ∈ X.H)
    (cov : Covers p (g.image X.B.frame.lab))
    (above : p = g.image X.B.frame.lab ∨ Below p (g.image X.B.frame.lab)) :
    (Below c (T.newRow X.B X.A X.c) ↔
      p = T.newRow X.B X.A X.c ∨ Below p (T.newRow X.B X.A X.c)) ∧
    ∃ h ∈ Y.L.groups, Covers p (h.image Y.B.frame.lab) ∧
      (p = h.image Y.B.frame.lab ∨ Below p (h.image Y.B.frame.lab)) := by
  have lab : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by
    rw [step.labels]
    rfl
  by_cases stay : g ∈ T.untouched
  · have eq := Finset.image_congr (step.stable_label stay)
    rw [eq] at cov above
    have ne : g ≠ T.fresh := fun e =>
      Finset.disjoint_left.mp (T.fresh_apart stay) step.root (e ▸ step.root)
    have h := step.untouched_group stay
    have cc := no_below_other h step.fresh_group ne (cp.trans cov)
    have pp := no_below_other h step.fresh_group ne cov
    rw [lab] at cc pp
    exact ⟨iff_of_false cc (not_or.mpr ⟨fun e => step.new (e ▸ old),pp⟩),g,h,cov,above⟩
  have next := step.covers hg stay
  have all := cov.trans next
  have proper : Below p (T.newRow X.B X.A X.c) := by
    rcases above with eq | strict
    · rw [eq]
      exact step.below hg stay
    exact next.below strict
  refine ⟨iff_of_true (all.below below) (.inr proper),T.fresh,step.fresh_group,?_⟩
  rw [lab]
  exact ⟨all,.inr proper⟩

theorem GateStack.strict_ancestors (tail : Y.GateStack π Z)
    (hp : p ∈ Y.H) (live : ∃ h ∈ Y.L.groups, p = h.image Y.B.frame.lab)
    (cp : Covers c p) (below : Below c p)
    (init : ∀ b ∈ Y.H, Below c b ↔ p = b ∨ Below p b) :
    (∀ b ∈ Z.H, Below c b ↔ p = b ∨ Below p b) ∧
    ∃ h ∈ Z.L.groups, Covers p (h.image Z.B.frame.lab) ∧
      (p = h.image Z.B.frame.lab ∨ Below p (h.image Z.B.frame.lab)) := by
  induction tail with
  | start =>
    obtain ⟨h,hh,eq⟩ := live
    refine ⟨init,h,hh,?_,.inl eq⟩
    rw [eq]
    exact fun x hx => ⟨x,hx,rfl,Finset.Subset.refl _⟩
  | move _ _ ih => exact ih
  | push prev step _ ih =>
    obtain ⟨rel,g,hg,cov,above⟩ := ih
    obtain ⟨next,rep⟩ := step.extend_cover hg cp below (prev.subset hp) cov above
    refine ⟨?_,rep⟩
    intro b hb
    rw [step.row] at hb
    rcases Finset.mem_insert.mp hb with rfl | old
    · exact next
    exact rel _ old

theorem Step.strict_ancestors (step : X.Step T Y r) (tail : Y.GateStack π Z)
    (hg : g ∈ X.L.groups) (gone : g ∉ T.untouched) :
    ∀ b ∈ Z.H, Below (g.image X.B.frame.lab) b ↔
      T.newRow X.B X.A X.c = b ∨ Below (T.newRow X.B X.A X.c) b := by
  have lab : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by
    rw [step.labels]
    rfl
  have mem : T.newRow X.B X.A X.c ∈ Y.H := by
    rw [step.row]
    exact Finset.mem_insert_self _ _
  have init : ∀ b ∈ Y.H, Below (g.image X.B.frame.lab) b ↔
      T.newRow X.B X.A X.c = b ∨ Below (T.newRow X.B X.A X.c) b := by
    intro b hb
    rw [step.row] at hb
    rcases Finset.mem_insert.mp hb with rfl | old
    · exact iff_of_true (step.below hg gone) (.inl rfl)
    exact iff_of_false (not_below_live hg old)
      (not_or.mpr ⟨fun e => step.new (e.symm ▸ old),step.not_below_old old⟩)
  exact (tail.strict_ancestors mem ⟨_,step.fresh_group,lab.symm⟩
    (step.covers hg gone) (step.below hg gone) init).1

theorem Step.height_absorbed {Z : Position W D K} (step : X.Step T Y r)
    (tail : Y.GateStack π Z.cut) (hg : g ∈ X.L.groups) (gone : g ∉ T.untouched)
    {a : Port n m} (ha : a ∈ g) :
    Z.rowHeight (g.image X.B.frame.lab) = X.p a + Z.rowHeight (T.newRow X.B X.A X.c) := by
  have old := X.B.frame.old g hg
  have mem : g.image X.B.frame.lab ∈ Z.H := by
    apply tail.subset
    rw [step.row]
    exact Finset.mem_insert_of_mem old
  have outside : g.image X.B.frame.lab ∉ ancestors Z.H (T.newRow X.B X.A X.c) := by
    intro h
    exact not_below_live hg old ((step.strict_ancestors tail hg gone _ mem).mpr
      (mem_ancestors.mp h).2)
  have eq : ancestors Z.H (g.image X.B.frame.lab) =
      insert (g.image X.B.frame.lab) (ancestors Z.H (T.newRow X.B X.A X.c)) := by
    ext b
    rw [mem_ancestors,Finset.mem_insert,mem_ancestors]
    by_cases h : b = g.image X.B.frame.lab
    · subst b
      exact iff_of_true ⟨mem,.inl rfl⟩ (.inl rfl)
    rw [or_iff_right h,or_iff_right (Ne.symm h)]
    exact and_congr_right (fun hb => step.strict_ancestors tail hg gone _ hb)
  rw [Position.rowHeight,eq,Finset.sum_insert outside]
  exact congrArg (fun z => z + Z.rowHeight (T.newRow X.B X.A X.c))
    (step.fee_absorbed tail hg gone ha)

end TriangleFree.Search.Cut
