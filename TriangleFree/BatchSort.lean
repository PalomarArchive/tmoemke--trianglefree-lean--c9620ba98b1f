-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BatchDisjoint
public import TriangleFree.BatchReorder

@[expose] public section

/-!
Sort the visits by a single order of the rows at all gates. Keep
the surviving rows in their original order, then append all vanishing
rows in their original order. Both the local projection and the whole
forest of tracked paths are unchanged by the permutation.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual GateTrack

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X Y V Z : Position W D K} {J L M : Fin n → List (ParitySite m)}
    {q : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}

inductive Partitioned (P V : Position W D K) : Position W D K →
    (Fin n → List (ParitySite m)) → (Fin n → List (ParitySite m)) →
    (Fin n → List (ParitySite m)) → Prop
  | start (h : P.Bare) : Partitioned P V P (fun _ => []) (fun _ => []) (fun _ => [])
  | move {X : Position W D K} {J L M : Fin n → List (ParitySite m)} {q A c}
      (prev : Partitioned P V X J L M) (act : Active X.L X.S X.G q A c) :
      Partitioned P V (X.refresh act) J L M
  | push {X Y : Position W D K} {J L M : Fin n → List (ParitySite m)}
      {k} {T : X.L.Round k} {r} (prev : Partitioned P V X J L M)
      (pos : X.Positive) (step : X.Step T Y r)
      (live : 0 < V.payment.fee (T.newRow X.B X.A X.c)) :
      Partitioned P V Y (fun v => J v ++ T.sites X.A v) (fun v => L v ++ T.sites X.A v) M
  | drop {X Y : Position W D K} {J L M : Fin n → List (ParitySite m)}
      {k} {T : X.L.Round k} {r} (prev : Partitioned P V X J L M)
      (pos : X.Positive) (step : X.Step T Y r)
      (zero : V.payment.fee (T.newRow X.B X.A X.c) = 0) :
      Partitioned P V Y (fun v => J v ++ T.sites X.A v) L (fun v => M v ++ T.sites X.A v)

theorem ProjectionHistory.partition (h : P.ProjectionHistory X J)
    (nn : ∀ a ∈ X.H, 0 ≤ V.payment.fee a) : ∃ L M, P.Partitioned V X J L M := by
  induction h with
  | start base => exact ⟨_,_,.start base⟩
  | move _ act ih =>
    obtain ⟨_,_,prev⟩ := ih nn
    exact ⟨_,_,.move prev act⟩
  | @push B C R i T r _ pos step ih =>
    rw [step.row] at nn
    obtain ⟨_,_,prev⟩ := ih (fun _ ha => nn _ (Finset.mem_insert_of_mem ha))
    rcases (nn _ (Finset.mem_insert_self _ _)).eq_or_lt with zero | live
    · exact ⟨_,_,.drop prev pos step zero.symm⟩
    exact ⟨_,_,.push prev pos step live⟩

theorem Partitioned.separate (funds : Z.FundedRows) (act : Active Z.L Z.S Z.G q A c)
    (hist : P.Partitioned (Z.refresh act) X J L M)
    {U : Position W D K} (mid : X.GateStack (fun _ => Finset.univ) U)
    {T : U.L.Round k} {r} (step : U.Step T Y r) (post : Y.GateStack (fun _ => Finset.univ) Z)
    (v) : ∀ a ∈ M v, ∀ b ∈ T.sites U.A v, a.Apart b := by
  induction hist with
  | start => simp
  | move _ active ih => exact ih ((GateStack.move .start active).append mid)
  | push _ _ first _ ih =>
    exact ih ((GateStack.push .start first (fun _ _ _ => Finset.mem_univ _)).append mid)
  | drop _ _ first zero ih =>
    intro a ha b hb
    rcases List.mem_append.mp ha with old | fresh
    · exact ih ((GateStack.push .start first (fun _ _ _ => Finset.mem_univ _)).append mid) a old b hb
    exact first.vanishing_apart mid step post funds act zero v a fresh b hb

end TriangleFree.Search.Position
