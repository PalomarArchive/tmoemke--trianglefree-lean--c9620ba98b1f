-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.EntryLayout
public import TriangleFree.Stored
public import TriangleFree.Charge
public import TriangleFree.FirstPrice
public import TriangleFree.Repaired

@[expose] public section

/-!
Enter the iterated search at the first contracted cycle. The ordering
of disjoint sites in the general projection need not coincide with the
first-cycle ordering. The two projections agree on every word and their
attained scores agree on the common domain.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual
open scoped Classical
noncomputable section

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

def fromBlank : (blank W).Round B.k where
  C := {
    left := fun i => .inl (B.C.left i)
    right := fun i => .inl (B.C.right i)
    left_inj := fun _ _ h => B.C.left_inj (Sum.inl.inj h)
    right_inj := fun _ _ h => B.C.right_inj (Sum.inl.inj h)
    separate := fun i j h => B.C.separate i j (Sum.inl.inj h)
    wire := by
      intro i
      simp [Layout.mate,Layout.marked,blank,B.C.wire] }
  visit := fun _ => none
  real i _ := ⟨_,_,rfl,rfl⟩
  center := by simp
  once := by simp

theorem entry_gate : B.fromBlank.AtGates := by
  intro i p q hl hr
  rw [← Sum.inl.inj hl,← Sum.inl.inj hr]
  exact B.same i

theorem entry_across :
    B.fromBlank.Across (directions B.word (fun _ => false)) := by
  intro i p q hl
  simp [fromBlank] at hl

theorem entry_last :
    B.fromBlank.Last (directions B.word (fun _ => false)) := by
  intro i
  simpa [fromBlank,Layout.mate,Layout.marked,blank,directions,aligned]
    using B.last i

theorem entry_away (p : Port n m) : B.fromBlank.away p ↔ B.outside p := by
  simp [Layout.Round.away, Layout.Round.off, fromBlank, outside]

theorem entry_fresh : B.fromBlank.fresh = Finset.univ.image B.C.left := by
  ext p
  have real (i : Fin B.k) : B.fromBlank.groupPart i = {B.C.left i} :=
    B.fromBlank.group_real (p := B.C.left i) rfl
  simp [Layout.Round.fresh,real,eq_comm]

theorem entry_layout : B.fromBlank.next B.positive = B.layout := by
  have wire : B.fromBlank.wire = B.exteriorMate := by
    funext p
    by_cases h : B.outside p
    · rw [Layout.Round.wire,ite_eq_left ((B.entry_away p).mpr h),exteriorMate,ite_eq_left h]; rfl
    simp [Layout.Round.wire,mt (B.entry_away p).mp h,exteriorMate,h]
  have groups : B.fromBlank.untouched = ∅ := by
    simp [Layout.Round.untouched,blank]
  simp [Layout.Round.next,layout,wire,B.entry_fresh,groups]

theorem entry_row :
    B.fromBlank.fresh.image (B.fromBlank.renew (Layout.startFrame W).lab
      (directions B.word (fun _ => false))) = B.C.markSet B.word := by
  rw [B.entry_fresh, Finset.image_image]
  apply Finset.image_congr
  intro i _
  rw [Function.comp_apply,B.fromBlank.renew_left _ _ (i := i) (p := B.C.left i) rfl]
  rfl

theorem entry_proj :
    B.fromBlank.proj B.word = B.C.firstProj B.word B.same := by
  have same (X : Word m) (p : Port n m) :
      B.fromBlank.project B.word (fun _ => X) p.1 p.2 =
      B.C.firstProject B.word B.same (fun _ => X) p.1 p.2 := by
    by_cases h : B.outside p
    · rw [B.fromBlank.project_outside _ _ _ ((B.entry_away p).mpr h),
        B.C.first_project_outside _ _ _ p h]
    unfold outside at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    have pair := B.fromBlank.project_pair B.word B.entry_gate (fun _ => X)
      i (p := B.C.left i) (q := B.C.right i) rfl rfl
    by_cases e : p = B.C.left i
    · rw [e,pair.1,B.C.first_project_mark]
    rw [hi e,pair.2,B.C.first_project_erased]
  funext v X a
  exact same X (v,a)

theorem entry_frame :
    Nonempty (Layout.Frame W {B.C.markSet B.word} B.layout (B.C.firstProj B.word B.same)) := by
  obtain ⟨E,_⟩ := B.fromBlank.update (Layout.startFrame W) _ B.positive
    B.entry_gate B.entry_across B.entry_last B.word (fun _ => rfl)
  have f : B.fromBlank.mapped B.word (fun _ => id) = B.C.firstProj B.word B.same :=
    B.entry_proj
  rw [B.entry_layout,B.entry_row,f] at E
  exact ⟨E⟩

theorem entry_preserved :
    Layout.Preserved W B.layout (B.C.firstProj B.word B.same) := by
  rw [← B.entry_layout,← B.entry_proj]
  exact B.fromBlank.preserved_next B.positive B.word (Layout.preserved_start W)

theorem entry_regular (reg : (blank W).Regular S G) :
    B.layout.Regular B.dom B.score := by
  have cert : B.fromBlank.Certified B.word S G (fun _ => false) :=
    B.fromBlank.certify B.start.peak (fun i => B.turns i)
  have regular := B.fromBlank.regular_next B.positive B.entry_gate B.entry_last cert reg
  have dom_eq : B.fromBlank.dom B.word S = B.dom := by
    unfold Layout.Round.dom
    rw [B.entry_proj]
    rfl
  rw [B.entry_layout,dom_eq] at regular
  refine regular.congr fun v X hX => ?_
  have fiber := B.fromBlank.fiber B.word S G v
  rw [B.entry_proj] at fiber
  exact fiber.unique (B.C.first_fiber B.word B.same S G v) (fun _ _ => rfl) X hX

theorem entry {F : Table n m ℚ} {d π : Port n m → ℝ}
    (eq : G = perturb F (d+π)) (ind : IndependentOn Finset.univ d)
    (anti : ∀ p, π (W.rev p) = -π p) :
    Nonempty (Stored W S (perturb F d) B.layout B.dom B.score {B.C.markSet B.word}) := by
  have adjusted : G = shift (perturb F d) π := by
    rw [eq,← priced_perturb]
    funext v X
    simp [priced,shift]
  have reg : (blank W).Regular S G := by
    rw [adjusted]
    exact Layout.regular_shift (seed W S F ind) ((blank W).legal_skew anti)
  obtain ⟨E⟩ := B.entry_frame
  refine ⟨B.C.firstProj B.word B.same,E,B.entry_preserved,fun _ => rfl,π,anti,0,
    by simp,by simp,?_,B.exchange,B.entry_regular reg⟩
  intro v
  have paid : priced (perturb F d) {B.C.markSet B.word} π 0 = G := by
    refine Eq.trans ?_ adjusted.symm
    funext u X
    simp [priced,shift]
  rw [paid]
  exact B.C.first_fiber B.word B.same S G v

end
end TriangleFree.Search.FirstCycle
