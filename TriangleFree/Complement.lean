-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Exchange

@[expose] public section

namespace TriangleFree
variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
variable {m : ℕ} {S : Finset (Word m)} {F : Word m → 𝕂}

def complementWord (B X : Word m) : Word m := fun k => xor (B k) (X k)

@[simp] theorem complement_twice (B X : Word m) : complementWord B (complementWord B X) = X := by
  funext k
  unfold complementWord
  cases B k <;> cases X k <;> rfl

theorem complement_flip (B X : Word m) (i j : Fin m) :
    complementWord B (flip X i j) = flip (complementWord B X) i j := by
  funext k
  simp only [complementWord, flip]
  split <;> cases B k <;> cases X k <;> rfl

omit [IsStrictOrderedRing 𝕂] in
theorem exchange_complement (h : Exchange S F) (B : Word m) :
    Exchange (S.image (complementWord B)) (fun Z => F (complementWord B Z)) := by
  intro U hu V hv i hi
  obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j, ne, hj, ha, hb, ge⟩ := h X hx Y hy i (fun e => hi (by simp [complementWord,e]))
  refine ⟨j, ne, ?_, ?_⟩
  · unfold complementWord
    cases B j <;> cases a : X j <;> cases b : Y j <;> simp_all
  rw [← complement_flip, ← complement_flip]
  simp only [complement_twice]
  exact ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, ge⟩

theorem dist_after_flip {X Y : Word m} {i j : Fin m} (ne : j ≠ i)
    (hi : X i ≠ Y i) (hj : X j ≠ Y j) : dist (flip X i j) Y + 2 = dist X Y := by
  have e (k : Fin m) : (if X k = Y k then 0 else 1 : ℕ) =
      (if flip X i j k = Y k then 0 else 1) + (if k = i then 1 else 0) +
      (if k = j then 1 else 0) := by
    by_cases h : k = i
    · subst k
      cases a : X i <;> cases b : Y i <;> simp_all [flip, ne.symm]
    by_cases g : k = j
    · subst k
      cases a : X j <;> cases b : Y j <;> simp_all [flip]
    simp [flip,h,g]
  unfold dist
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [IsStrictOrderedRing 𝕂] in
theorem even_of_exchange (h : Exchange S F) : EvenDomain S := by
  intro X hx Y hy
  induction X using (measure (fun Z => dist Z Y)).wf.induction with
  | h X ih =>
    by_cases e : X = Y
    · rw [(dist_zero_iff X Y).mpr e]
      exact ⟨0,rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    obtain ⟨j,ne,hj,ha,_⟩ := h _ hx _ hy i hi
    have d := dist_after_flip ne hi hj
    have small := ih _ (show dist (flip X i j) Y < dist X Y by omega) ha
    rw [← d]
    exact small.add (by exact ⟨1,rfl⟩)

theorem twoMax_of_exchange (h : Exchange S F) : TwoMax S F := by
  intro p X Y diff hx hy only
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  obtain ⟨j,ne,_,maxX,_⟩ := max_exchange (exchange_adjust h p) hx hy hi
  rcases only _ maxX with eq | eq
  · have nope := congrFun eq i
    cases a : X i <;> simp [flip,a] at nope
  rw [← eq, ← Exposure.card_support]
  have e : Exposure.support X (flip X i j) = {i,j} := by
    ext k
    simp only [Exposure.mem_support, Finset.mem_insert, Finset.mem_singleton]
    unfold flip
    split <;> cases X k <;> simp_all
  rw [e, Finset.card_pair ne.symm]

theorem exchange_iff_twoMax : Exchange S F ↔ TwoMax S F :=
  ⟨twoMax_of_exchange, exchange_of_twoMax⟩

theorem even_complement (h : EvenDomain S) (B : Word m) :
    EvenDomain (S.image (complementWord B)) := by
  intro U hu V hv
  obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hv
  have eq : dist (complementWord B X) (complementWord B Y) = dist X Y := by
    apply Finset.sum_congr rfl
    intro k _
    have cmp : complementWord B X k = complementWord B Y k ↔ X k = Y k := by
      simp only [complementWord]
      cases B k <;> cases X k <;> cases Y k <;> decide
    by_cases hxy : X k = Y k
    · simp [cmp.mpr hxy, hxy]
    · simp [mt cmp.mp hxy, hxy]
  rw [eq]
  exact h _ hx _ hy

end TriangleFree
