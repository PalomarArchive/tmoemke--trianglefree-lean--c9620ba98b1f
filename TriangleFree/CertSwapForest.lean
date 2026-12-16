-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwap
public import TriangleFree.LocalRetain
public import TriangleFree.LocalProjection

@[expose] public section

/-!
Swapping independent rounds in a history preserves the decoded forest,
including all tests performed before and after these two rounds.
-/
namespace TriangleFree.Search
open TriangleFree.Dual Layout.Round

namespace Position.GateTrack
variable {m : ℕ} {I J : List (ParitySite m)}

theorem swap_trailing (L M : List (ParitySite m))
    (apart : ∀ s ∈ I, ∀ r ∈ J, s.Apart r) (f : Word m → Word m) (t : GateTrack m) :
    t.across f (L ++ I ++ J ++ M) = t.across f (L ++ J ++ I ++ M) := by
  induction L generalizing f t with
  | nil =>
    obtain ⟨e,c⟩ := commute_blocks apart f t
    simp only [List.nil_append]
    rw [(append_blocks (I ++ J) M f t).2,(append_blocks I J f t).1,
      (append_blocks I J f t).2,e,c,(append_blocks (J ++ I) M f t).2,
      (append_blocks J I f t).1,(append_blocks J I f t).2]
  | cons s _ ih => exact ih (s.project ∘ f) (t.push s (key f s))

theorem Retains.swap_trailing (L M : List (ParitySite m))
    (apart : ∀ s ∈ I, ∀ r ∈ J, s.Apart r) :
    Retains (L ++ I ++ J ++ M) (L ++ J ++ I ++ M) := by
  induction L with
  | nil => exact .swap apart
  | cons s _ ih => exact .keep s ih

end Position.GateTrack

namespace Cut.Step
variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Cut W D K} {T : X.L.Round k} {r : Port n m}

theorem swap_forest (first : X.Step T Y r) (S : Y.L.Round j)
    (stay : T.fresh ∈ S.untouched) (apart : ∀ a, ¬S.away a → T.away a)
    (B : Assignment n m) (L M : Fin n → List (ParitySite m)) :
    Position.forestAt (fun v => L v ++ T.sites X.A v ++ S.sites B v ++ M v) =
      Position.forestAt (fun v => L v ++ S.sites B v ++ T.sites X.A v ++ M v) := by
  have sep := T.clear_either S first.pos first.layout stay apart
  funext v
  exact Position.GateTrack.swap_trailing (L v) (M v) (sep_visits sep X.A B v) id
    (Position.GateTrack.empty m)

end Cut.Step
end TriangleFree.Search
