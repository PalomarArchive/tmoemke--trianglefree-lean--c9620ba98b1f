-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalCommute

@[expose] public section

/-!
A surviving forest can be obtained by deleting visits at arbitrary
indices. Each deleted visit must be independent of all later visits
that remain. The latter can be nested and may also be permuted past
one another when their supports are disjoint.
-/
namespace TriangleFree.Search.Position.GateTrack

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ}
    {L R M : List (ParitySite m)} {f : Word m → Word m} {t : GateTrack m}

theorem append_blocks (L R : List (ParitySite m)) (f : Word m → Word m) (t : GateTrack m) :
    ParitySites.project (L ++ R) ∘ f = ParitySites.project R ∘ (ParitySites.project L ∘ f) ∧
    t.across f (L ++ R) = (t.across f L).across (ParitySites.project L ∘ f) R := by
  induction L generalizing f t with
  | nil => exact ⟨rfl,rfl⟩
  | cons s L ih => exact ih (s.project ∘ f) (t.push s (key f s))

inductive Retains : List (ParitySite m) → List (ParitySite m) → Prop
  | refl (L : List (ParitySite m)) : Retains L L
  | keep {L R : List (ParitySite m)} (s : ParitySite m) (rest : Retains L R) : Retains (s :: L) (s :: R)
  | omitBlock {L R M : List (ParitySite m)} (rest : Retains L R)
      (apart : ∀ s ∈ M, ∀ r ∈ R, s.Apart r) : Retains (M ++ L) R
  | swap {L R M : List (ParitySite m)} (apart : ∀ s ∈ L, ∀ r ∈ R, s.Apart r) :
      Retains (L ++ R ++ M) (R ++ L ++ M)
  | trans {L M R : List (ParitySite m)} (left : Retains L M) (right : Retains M R) : Retains L R

namespace Retains

theorem suffix (L R : List (ParitySite m)) : Retains (L ++ R) L := by
  induction L with
  | nil => simpa using (Retains.omitBlock (M := R) (.refl []) (by simp))
  | cons s _ ih => exact .keep s ih

theorem refs (cut : Retains L R) (all : (t.across f L).Refs S F) :
    (t.across f R).Refs S F := by
  induction cut generalizing f t with
  | refl => exact all
  | keep s _ ih => exact ih (f := s.project ∘ f) (t := t.push s (key f s)) all
  | @omitBlock L R M _ apart ih =>
    rw [(append_blocks M L f t).2] at all
    exact Refs.omit_before apart (ih all)
  | @swap L R M apart =>
    obtain ⟨eq,c⟩ := commute_blocks apart f t
    rw [(append_blocks (L ++ R) M f t).2,(append_blocks L R f t).1,
      (append_blocks L R f t).2,eq,c] at all
    rw [(append_blocks (R ++ L) M f t).2,(append_blocks R L f t).1,
      (append_blocks R L f t).2]
    exact all
  | trans _ _ left right => exact right (left all)

end Retains
end TriangleFree.Search.Position.GateTrack
