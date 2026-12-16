-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ParitySites

@[expose] public section

/-!
Project the parity of the paired occupancy arguments, maximizing over
their values. A difference of the projected words can occur only away
from every pair. Lifting a projected exchange restores the parity of
each pair independently in each output.
-/
namespace TriangleFree.Occupy
open Finset ParitySites
variable {m : ℕ} {S : Finset (Word m)} {F : Word m → ℚ}
    {X Y A C : Word m} {i j : Fin m} {L : List (ParitySite m)}

def Outside (L : List (ParitySite m)) (k : Fin m) :=
  ∀ s ∈ L, k ≠ s.i ∧ k ≠ s.j

theorem partner_outside (apart : L.Pairwise ParitySite.Apart)
    (diff : ∀ s ∈ L, X s.i ≠ Y s.i ∧ X s.j ≠ Y s.j)
    (ne : project L X j ≠ project L Y j) : Outside L j ∧ X j ≠ Y j := by
  have off : Outside L j := by
    intro s hs
    constructor
    · rintro rfl
      obtain ⟨a,b⟩ := diff s hs
      rw [(simultaneous apart X s hs).1,(simultaneous apart Y s hs).1] at ne
      have test : ∀ (r u v w z : Bool), u ≠ v → w ≠ z →
          xor r (xor u w) = xor r (xor v z) := by decide
      exact ne (test _ _ _ _ _ a b)
    · rintro rfl
      rw [(simultaneous apart X s hs).2,(simultaneous apart Y s hs).2] at ne
      exact ne rfl
  rw [outside off,outside off] at ne
  exact ⟨off,ne⟩

theorem agree_pair (apart : L.Pairwise ParitySite.Apart)
    (oi : Outside L i) (oj : Outside L j)
    (eq : project L A = flip (project L X) i j) (s : ParitySite m) (hs : s ∈ L) :
    A s.i = X s.i ↔ A s.j = X s.j := by
  have ne : ¬(s.i = i ∨ s.i = j) := not_or.mpr ⟨(oi s hs).1.symm,(oj s hs).1.symm⟩
  have h := congrFun eq s.i
  rw [(simultaneous apart A s hs).1,flip,ite_eq_right ne,(simultaneous apart X s hs).1] at h
  have test : ∀ (r a b c d : Bool), xor r (xor a b) = xor r (xor c d) → (a = c ↔ b = d) :=
    by decide
  exact test _ _ _ _ _ h

theorem agree_outside (eq : project L A = flip (project L X) i j) {k : Fin m}
    (hk : Outside L k) : A k = flip X i j k := by
  have h := congrFun eq k
  simpa only [flip,outside hk] using h

theorem exchange_lift (ex : Exchange S F) (hx : X ∈ S) (hy : Y ∈ S)
    (apart : L.Pairwise ParitySite.Apart)
    (diff : ∀ s ∈ L, X s.i ≠ Y s.i ∧ X s.j ≠ Y s.j)
    (oi : Outside L i) (ne : X i ≠ Y i) :
    ∃ j, j ≠ i ∧ X j ≠ Y j ∧ Outside L j ∧ ∃ A ∈ S, ∃ C ∈ S,
      project L A = flip (project L X) i j ∧ project L C = flip (project L Y) i j ∧
      F X + F Y ≤ F A + F C := by
  have di : project L X i ≠ project L Y i := by rwa [outside oi,outside oi]
  obtain ⟨j,ji,dj,ha,hc,ineq⟩ := ParitySites.exchange L ex
    _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) i di
  obtain ⟨oj,neq⟩ := partner_outside apart diff dj
  have hf := ParitySites.fiber L S F
  obtain ⟨A,hA,ea,fa⟩ := hf.attained _ ha
  obtain ⟨C,hC,ec,fc⟩ := hf.attained _ hc
  refine ⟨j,ji,neq,oj,A,hA,C,hC,ea,ec,?_⟩
  rw [fa,fc]
  exact (add_le_add (hf.bound X hx) (hf.bound Y hy)).trans ineq

end TriangleFree.Occupy
