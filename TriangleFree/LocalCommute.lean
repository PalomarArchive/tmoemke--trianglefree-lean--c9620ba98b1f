-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LocalHistory

@[expose] public section

/-!
Removing a block of local roots created before later disjoint
visits. The later visits can themselves be nested. Commuting the
first block past all of them preserves the path names, the zero
conditions, and the final projection on every original word.
-/
namespace TriangleFree.Search.Position.GateTrack

variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℝ}
    {L R : List (ParitySite m)} {s : ParitySite m}
    {f : Word m → Word m} {t : GateTrack m}

theorem commute_one (disjoint : ∀ r ∈ R, s.Apart r) (f : Word m → Word m) (t : GateTrack m) :
    ParitySites.project R ∘ (s.project ∘ f) = s.project ∘ (ParitySites.project R ∘ f) ∧
    (t.push s (key f s)).across (s.project ∘ f) R =
      (t.across f R).push s (key (ParitySites.project R ∘ f) s) := by
  induction R generalizing f t with
  | nil => exact ⟨rfl,rfl⟩
  | cons r R ih =>
    have apart := disjoint r List.mem_cons_self
    have eq : r.project ∘ (s.project ∘ f) = s.project ∘ (r.project ∘ f) :=
      funext fun U => (s.commute _ apart _).symm
    obtain ⟨e,h⟩ := ih (fun q hq => disjoint q (List.mem_cons_of_mem _ hq))
      (r.project ∘ f) (t.push r (key f r))
    constructor
    · change ParitySites.project R ∘ (r.project ∘ (s.project ∘ f)) = _
      rw [eq]
      exact e
    rw [across,across,eq,key_apart (apart_symm apart),commute_push apart]
    rwa [key_apart (g := f) apart] at h

theorem commute_blocks (disjoint : ∀ s ∈ L, ∀ r ∈ R, s.Apart r)
    (f : Word m → Word m) (t : GateTrack m) :
    ParitySites.project R ∘ (ParitySites.project L ∘ f) =
      ParitySites.project L ∘ (ParitySites.project R ∘ f) ∧
    (t.across f L).across (ParitySites.project L ∘ f) R =
      (t.across f R).across (ParitySites.project R ∘ f) L := by
  induction L generalizing f t with
  | nil => exact ⟨rfl,rfl⟩
  | cons s L ih =>
    obtain ⟨eq,h⟩ := commute_one (disjoint s List.mem_cons_self) f t
    obtain ⟨e,r⟩ := ih (fun q hq => disjoint q (List.mem_cons_of_mem _ hq))
      (s.project ∘ f) (t.push s (key f s))
    rw [eq] at e r
    rw [h] at r
    exact ⟨e,r⟩

theorem Refs.omit_before (disjoint : ∀ s ∈ L, ∀ r ∈ R, s.Apart r)
    (refs : ((t.across f L).across (ParitySites.project L ∘ f) R).Refs S F) :
    (t.across f R).Refs S F := by
  rw [(commute_blocks disjoint f t).2] at refs
  exact refs.before

end TriangleFree.Search.Position.GateTrack
