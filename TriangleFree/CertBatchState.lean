-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchFee
public import TriangleFree.CertLift

@[expose] public section

/-!
Maintain a single original lift through any number of releases.
Z is the initial position of the final price step, V its endpoint.
X is a retained prefix of the stack. Only V's prices govern the
bound. The lift must still maximize at Z as well.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual
open TriangleFree.Search.Position (mem_defects)

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {Z U V : Position W D K}
    {q : Port n m → ℝ} {c : Port n m → Bool} {A : Assignment n m}
    {r : Port n m} {T : X.L.Round k}

structure BatchState (X : Cut W D K) (Z V : Position W D K) where
  q : Port n m → ℝ
  A : Assignment n m
  c : Port n m → Bool
  now : Active X.L X.S X.G q A c
  lift : Assignment n m
  top : ∀ v, MaxWord (D v) (Z.paid v) (lift v)
  before : Z.B.project lift = Z.A
  here : X.B.project lift = A
  zero : (X.realize now).ZeroAgreement
  faults : V.SameFaults (X.realize now)
  scores : (X.realize now).paid = V.paid
  cap : (X.realize now).value = V.value
  fees : ∀ a ∈ X.H, (X.realize now).payment.fee a = V.payment.fee a

namespace BatchState

theorem initial (act : Active Z.L Z.S Z.G q Z.A Z.c) (agree : (Z.refresh act).ZeroAgreement) :
    Nonempty (Z.cut.BatchState Z (Z.refresh act)) := by
  obtain ⟨B,h,eq,_⟩ := Z.lift
  exact ⟨q,Z.A,Z.c,act,B,h,funext eq,funext eq,agree,
    ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩,
    rfl,rfl,fun _ _ => rfl⟩

theorem forget (act : Light X.L X.S X.G q A c)
    (s : (X.refresh act).BatchState Z V) : Nonempty (X.BatchState Z V) :=
  ⟨s.q,s.A,s.c,s.now,s.lift,s.top,s.before,s.here,s.zero,s.faults,s.scores,s.cap,s.fees⟩

theorem row_zero (s : Y.BatchState Z V) (step : X.Step T Y r)
    (zero : V.payment.fee (T.newRow X.B X.A X.c) = 0) : s.q r = 0 := by
  have lab : T.fresh.image Y.B.frame.lab = T.newRow X.B X.A X.c := by rw [step.labels]; rfl
  have eq := s.fees _ (Y.B.frame.old _ step.fresh_group)
  rw [lab] at eq
  have h : (Y.realize s.now).payment.fee (T.fresh.image Y.B.frame.lab) = s.q r :=
    (Y.realize s.now).payment.live _ step.fresh_group _ step.root
  rw [lab] at h
  exact h.symm.trans (eq.trans zero)

end BatchState

theorem Step.faults_at (step : X.Step T Y r) (same : V.L = Y.L)
    (layout : U.L = X.L) (agree : ∀ p ∈ T.fresh, V.A p.1 p.2 = V.c p)
    (reopen : Reopened (X := X) T Y V.A V.c U.A U.c) : V.SameFaults U := by
  have keep (g) (hg : g ∈ T.untouched) (p) (hp : p ∈ g) :
      U.c p = V.c p ∧ U.A p.1 p.2 = V.A p.1 p.2 :=
    ⟨reopen.kept g hg p hp,reopen.exterior p (T.untouched_away hg hp)⟩
  have survives (p) (hp : V.markFault p) : ∃ g ∈ T.untouched, p ∈ g := by
    obtain ⟨⟨g,hg,hp⟩,bad⟩ := hp
    rw [same,step.layout] at hg
    exact ⟨_,((T.mem_next step.pos).mp hg).resolve_left (fun e => bad (agree p (e ▸ hp))),hp⟩
  refine ⟨fun p => ?_,fun p => ?_,fun p h => ?_,fun p hp => ?_⟩
  · rw [mem_defects,mem_defects,layout,same]
    exact reopen.ordinary p
  · constructor
    · rintro ⟨⟨g,hg,mem⟩,ne⟩
      rw [layout] at hg
      have live : g ∈ T.untouched := by_contra fun no => ne (reopen.restored g hg no p mem)
      obtain ⟨hc,ha⟩ := keep _ live p mem
      exact ⟨⟨_,by rw [same]; exact step.untouched_group live,mem⟩,by rwa [← hc,← ha]⟩
    intro hp
    obtain ⟨g,hg,mem⟩ := survives p hp
    obtain ⟨hc,ha⟩ := keep _ hg p mem
    exact ⟨⟨_,by rw [layout]; exact (T.mem_untouched.mp hg).1,mem⟩,by rw [ha,hc]; exact hp.2⟩
  · have away : T.away p := by
      by_contra no
      exact mem_defects.mp h (by rw [same,step.layout,
        show (T.next step.pos).wire p = p from ite_eq_right no])
    exact ⟨by rw [layout,same,step.layout]; exact (ite_eq_left away).symm,
      reopen.exterior p away⟩
  obtain ⟨g,hg,mem⟩ := survives p hp
  exact keep _ hg p mem

end TriangleFree.Search.Cut
