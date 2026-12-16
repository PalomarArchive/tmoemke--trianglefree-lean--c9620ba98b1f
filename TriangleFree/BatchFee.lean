-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveBare
public import TriangleFree.LiveRecovery
public import TriangleFree.LiveTracePath

@[expose] public section

/-!
A hidden charge remains positive during a final price segment. Every
disappearing row is therefore a singleton at any maximizing lift of
the prescribed output, even when some other wires disagree.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y Z P V : Position W D K} {U : Assignment n m}
    {q : Port n m → ℝ} {c : Port n m → Bool}

def FundedRows (X : Position W D K) := ∀ a ∈ X.H, 0 < X.payment.fee a

theorem FundedRows.refresh {A : Assignment n m} (h : X.FundedRows)
    (act : Active X.L X.S X.G q A c) (pos : (X.refresh act).Positive) :
    (X.refresh act).FundedRows := by
  intro a ha
  by_cases live : ∃ g ∈ X.L.groups, g.image X.B.frame.lab = a
  · obtain ⟨g,hg,rfl⟩ := live
    obtain ⟨p,hp⟩ := X.L.present _ hg
    exact (pos p ⟨_,hg,hp⟩).trans_eq ((X.refresh act).payment.live g hg p hp).symm
  have off : ∀ g ∈ X.L.groups, g.image X.B.frame.lab ≠ a := fun g hg e => live ⟨_,hg,e⟩
  exact (h a ha).trans_eq ((X.payment.fixed a ha off).trans
    ((X.refresh act).payment.fixed a ha off).symm)

theorem PaidPath.funded_from (path : P.PaidPath Z) (base : P.FundedRows) : Z.FundedRows := by
  induction path with
  | start => exact base
  | switch prev act ih => exact ih.refresh act prev.positive
  | move _ tr pos ih =>
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    exact ih.refresh act pos
  | @insert X Y V j l T r _ step tr pos ih =>
    obtain ⟨_,act,rfl⟩ := tr.as_refresh
    intro a ha
    by_cases live : ∃ g ∈ Y.L.groups, g.image Y.B.frame.lab = a
    · obtain ⟨g,hg,rfl⟩ := live
      obtain ⟨p,hp⟩ := Y.L.present _ hg
      exact (pos p ⟨_,hg,hp⟩).trans_eq ((Y.refresh act).payment.live g hg p hp).symm
    have off : ∀ g ∈ Y.L.groups, g.image Y.B.frame.lab ≠ a := fun g hg e => live ⟨_,hg,e⟩
    change a ∈ Y.H at ha
    have old : a ∈ X.H := by
      have cases := ha
      rw [step.row] at cases
      refine (Finset.mem_insert.mp cases).resolve_left fun e => ?_
      apply off _ step.fresh_group
      rw [step.labels,e]
      rfl
    exact (ih _ old).trans_eq ((step.fees _ old).symm.trans
      ((Y.payment.fixed _ ha off).trans ((Y.refresh act).payment.fixed _ ha off).symm))

theorem PaidPath.funded_rows (path : P.PaidPath Z) (base : P.H = ∅) : Z.FundedRows :=
  path.funded_from (by simp [FundedRows,base])

def ZeroAgreement (V : Position W D K) :=
  ∀ g ∈ V.L.groups, ∀ p ∈ g, V.p p = 0 →
    ∀ a ∈ g, V.A a.1 a.2 = V.c a

theorem ZeroAgreement.one (agree : V.ZeroAgreement) (g) (hg : g ∈ V.L.groups)
    (p) (hp : p ∈ g) (zero : V.p p = 0) : ∃! a, a ∈ g ∧ V.A a.1 a.2 = true := by
  obtain ⟨a,⟨ha,on⟩,uniq⟩ := V.now.single _ hg
  have e := agree g hg p hp zero
  exact ⟨a,⟨ha,(e _ ha).trans on⟩,fun b hb => uniq b ⟨hb.1,(e _ hb.1).symm.trans hb.2⟩⟩

theorem FundedRows.row_one (h : Z.FundedRows) (act : Active Z.L Z.S Z.G q Z.A Z.c)
    (agree : (Z.refresh act).ZeroAgreement) (eq : Z.B.project U = Z.A)
    (a) (ha : a ∈ Z.H) (zero : (Z.refresh act).payment.fee a = 0) :
    ones U a = 1 := by
  by_cases live : ∃ g ∈ Z.L.groups, g.image Z.B.frame.lab = a
  · obtain ⟨g,hg,rfl⟩ := live
    obtain ⟨p,hp⟩ := Z.L.present _ hg
    have hz := ((Z.refresh act).payment.live g hg p hp).symm.trans zero
    rw [ones_eq_one]
    apply Z.B.frame.live_one hg
    change ∃! p, p ∈ g ∧ Z.B.project U p.1 p.2 = true
    rw [eq]
    exact agree.one _ hg _ hp hz
  have off : ∀ g ∈ Z.L.groups, g.image Z.B.frame.lab ≠ a := fun g hg e => live ⟨_,hg,e⟩
  exact ((h a ha).ne' ((Z.payment.fixed _ ha off).trans
      (((Z.refresh act).payment.fixed _ ha off).symm.trans zero))).elim

theorem SameFaults.chain {R : Position W D K} (h : V.SameFaults X) (s : X.SameFaults R) :
    V.SameFaults R := by
  refine ⟨fun p => (s.plain p).trans (h.plain p),fun p => (s.marks p).trans (h.marks p),?_,?_⟩
  · intro p hp
    obtain ⟨e,f⟩ := h.ordinary p hp
    obtain ⟨g,i⟩ := s.ordinary p ((h.plain p).mpr hp)
    exact ⟨g.trans e,i.trans f⟩
  intro p hp
  obtain ⟨e,f⟩ := h.marked p hp
  obtain ⟨g,i⟩ := s.marked p ((h.marks p).mpr hp)
  exact ⟨g.trans e,i.trans f⟩

end TriangleFree.Search.Position
