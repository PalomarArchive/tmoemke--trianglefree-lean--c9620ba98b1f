-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchSort

@[expose] public section

/-!
The local part of scheduling a simultaneous removal is unconditional.
It handles any number of interleavings, including histories in which
several later cycles visit the same real gate.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y V Z : Position W D K} {J L M : Fin n → List (ParitySite m)}
    {q : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}

namespace GateTrack
variable {B C E : List (ParitySite m)}

structure Shuffles (B C : List (ParitySite m)) : Prop where
  later : ∀ R, Retains (B ++ R) (C ++ R)
  proj : ∀ f, ParitySites.project B ∘ f = ParitySites.project C ∘ (f : Word m → Word m)
  move : ∀ f (t : GateTrack m), t.across f B = t.across f C

theorem Shuffles.refl (B : List (ParitySite m)) : Shuffles B B :=
  ⟨fun _ => .refl _,fun _ => rfl,fun _ _ => rfl⟩

theorem Shuffles.trans (left : Shuffles B C) (right : Shuffles C E) : Shuffles B E :=
  ⟨fun R => (left.later R).trans (right.later R),fun f => (left.proj f).trans (right.proj f),
    fun f t => (left.move f t).trans (right.move f t)⟩

theorem Shuffles.append (h : Shuffles B C) (E) : Shuffles (B ++ E) (C ++ E) := by
  refine ⟨fun R => by simpa only [List.append_assoc] using h.later (E ++ R),?_,?_⟩
  · intro f
    rw [(append_blocks B E f (empty m)).1,(append_blocks C E f (empty m)).1,h.proj f]
  intro f t
  rw [(append_blocks B E f t).2,(append_blocks C E f t).2,h.proj f,h.move f t]

theorem Shuffles.swap (B : List (ParitySite m))
    (apart : ∀ s ∈ C, ∀ r ∈ E, s.Apart r) :
    Shuffles (B ++ C ++ E) (B ++ E ++ C) := by
  induction B with
  | nil =>
    simp only [List.nil_append]
    exact ⟨fun _ => .swap apart,fun f => (append_blocks C E f (empty m)).1.trans
      ((commute_blocks apart f (empty m)).1.trans (append_blocks E C f (empty m)).1.symm),
      fun f t => (append_blocks C E f t).2.trans
        ((commute_blocks apart f t).2.trans (append_blocks E C f t).2.symm)⟩
  | cons s B ih =>
    exact ⟨fun R => .keep s (ih.later R),fun f => ih.proj (s.project ∘ f),
      fun f t => ih.move (s.project ∘ f) (t.push s (key f s))⟩

theorem Shuffles.prefix (h : Shuffles B (C ++ E)) : Retains B C := by
  have r : Retains B (C ++ E) := by simpa using h.later []
  exact r.trans (Retains.suffix C E)

end GateTrack

theorem Partitioned.shuffle (funds : Z.FundedRows) (act : Active Z.L Z.S Z.G q A c)
    (hist : P.Partitioned (Z.refresh act) X J L M)
    (tail : X.GateStack (fun _ => Finset.univ) Z) (v) :
    Shuffles (J v) (L v ++ M v) ∧ (M v).Pairwise ParitySite.Apart := by
  induction hist with
  | start => exact ⟨.refl _,by simp⟩
  | move _ active ih => exact ih ((GateStack.move .start active).append tail)
  | @push B C J L M k T r prev _ step _ ih =>
    obtain ⟨before,pair⟩ := ih ((GateStack.push .start step (fun _ _ _ => Finset.mem_univ _)).append tail)
    have sep := prev.separate funds act .start step tail v
    exact ⟨(before.append _).trans (.swap (L v) sep),pair⟩
  | @drop B C J L M k T r prev _ step _ ih =>
    obtain ⟨before,pair⟩ := ih ((GateStack.push .start step (fun _ _ _ => Finset.mem_univ _)).append tail)
    have sep := prev.separate funds act .start step tail v
    exact ⟨by simpa only [List.append_assoc] using before.append (T.sites B.A v),
      List.pairwise_append.mpr ⟨pair,T.sites_pairwise B.A v,sep⟩⟩

theorem ProjectionHistory.sort (hist : P.ProjectionHistory Z J) (funds : Z.FundedRows)
    (act : Active Z.L Z.S Z.G q A c) :
    ∃ L M, P.Partitioned (Z.refresh act) Z J L M ∧
      (∀ v, Retains (J v) (L v) ∧ (M v).Pairwise ParitySite.Apart ∧
        Z.B.f v = ParitySites.project (L v ++ M v) ∘ id) ∧
      forestAt J = forestAt (fun v => L v ++ M v) := by
  obtain ⟨L,M,h⟩ := hist.partition (V := Z.refresh act) (Z.refresh act).payment.nonneg
  have all := h.shuffle funds act .start
  refine ⟨L,M,h,fun v => ⟨(all v).1.prefix,(all v).2,(hist.map v).trans ((all v).1.proj id)⟩,?_⟩
  exact funext fun v => (all v).1.move id (empty m)

end TriangleFree.Search.Position
