-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Turns
public import TriangleFree.ParitySites

@[expose] public section

/-!
Projecting sites inside the old components can split components but
cannot join any two of them. We take all the projections at once, so
the proof does not need a component hypothesis on the intermediate graphs.
-/
namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ} {S : Finset (Word m)} {F H : Word m → 𝕂}
  {X Y : Word m} {i j : Fin m} {C : Finset (Fin m)} {f : Word m → Word m}

/-- A product cut cannot be crossed by a turn. Otherwise copying one
side of the turn would give a tight word differing in just one bit. -/
theorem turnClosed_of_splice (h : Exchange S F) (hx : MaxWord S F X)
    (hs : ∀ Y, MaxWord S F Y → MaxWord S F (splice X Y C)) :
    TurnClosed S F X C := by
  have one (i j) (ht : Turn S F X i j) (hi : i ∈ C) : j ∈ C := by
    by_contra hj
    have ne : X i ≠ splice X (flip X i j) C i := by simp [splice, hi, flip]
    obtain ⟨k, hk, htk, _⟩ := tight_exchange h hx (hs _ ht.2) ne
    by_cases hc : k ∈ C
    · have hkj : k ≠ j := fun e => hj (e ▸ hc)
      simp [splice, flip, hc, htk.1.symm, hkj] at hk
    simp [splice, hc] at hk
  exact fun i j ht => ⟨one i j ht, one j i (turn_symm ht)⟩

theorem FiberMax.transfer_closed (hf : FiberMax S F f H) (h : Exchange S F)
    (h' : Exchange (S.image f) H) (hx : MaxWord S F X) (hc : TurnClosed S F X C)
    (he : ∀ U V, f (splice U V C) = splice (f U) (f V) C) :
    TurnClosed (S.image f) H (f X) C := by
  refine turnClosed_of_splice h' (hf.tight hx).1 ?_
  intro Y hy
  obtain ⟨Z,hz,rfl,_⟩ := hf.lift hy
  rw [← he]
  exact (hf.tight (max_splice h hx hz hc)).1

theorem ParitySite.project_splice (s : ParitySite m) (hc : s.i ∈ C ↔ s.j ∈ C)
    (X Y : Word m) :
    s.project (splice X Y C) = splice (s.project X) (s.project Y) C := by
  funext k
  by_cases hi : k = s.i
  · subst k
    simp only [s.mark, splice, hc]
    split <;> rfl
  by_cases hj : k = s.j
  · subst k; simp [splice, s.erased]
  simp [s.outside _ hi hj, splice]

namespace ParitySites
variable {L : List (ParitySite m)}

theorem project_splice (hc : ∀ s ∈ L, s.i ∈ C ↔ s.j ∈ C) (X Y : Word m) :
    project L (splice X Y C) = splice (project L X) (project L Y) C := by
  induction L generalizing X Y with
  | nil => rfl
  | cons s L ih =>
    simp only [project, Function.comp_apply, s.project_splice (hc _ (by simp))]
    exact ih (fun t ht => hc _ (List.mem_cons_of_mem _ ht)) _ _

theorem project_closed (h : Exchange S F) (hx : MaxWord S F X)
    (hc : TurnClosed S F X C) (sites : ∀ s ∈ L, s.i ∈ C ↔ s.j ∈ C) :
    TurnClosed (S.image (project L)) (score L S F) (project L X) C :=
  (fiber L S F).transfer_closed h (exchange L h) hx hc (project_splice sites)

/-- No two old components merge, even when several sites lie in the same one. -/
theorem no_merge (h : Exchange S F) (hx : MaxWord S F X)
    (internal : ∀ s ∈ L, TurnComponent S F X s.i s.j)
    (path : TurnComponent (S.image (project L)) (score L S F) (project L X) i j) :
    TurnComponent S F X i j := by
  have inside (u : Fin m) (s : ParitySite m) (hs : s ∈ L) :
      s.i ∈ turnBlock S F X u ↔ s.j ∈ turnBlock S F X u := by
    rw [mem_turnBlock, mem_turnBlock]
    exact ⟨fun a => Relation.EqvGen.trans _ _ _ a (internal s hs),
      fun a => Relation.EqvGen.trans _ _ _ a (.symm _ _ (internal s hs))⟩
  unfold TurnComponent at *
  induction path with
  | rel i j t =>
    apply (mem_turnBlock _ _).mp
    exact (project_closed h hx (turnBlock_closed _ _ _ i) (inside i) _ _ t).mp
      (turnBlock_self _ _ _ _)
  | refl i => exact .refl i
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end ParitySites
end TriangleFree
