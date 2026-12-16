-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ActiveGeneric

@[expose] public section

/-!
The adjoined center at an arbitrary maximizing assignment of the
contracted system. Once the selected mark agrees, the exterior
disagreements are the only possible targets.
-/
namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
  {W : Wires n m} (B : FirstCycle W S G D)

def bits (U : Assignment n m) (i : Fin B.k) : Port n m ⊕ Fin B.k → Bool :=
  Sum.elim (fun p => U p.1 p.2) (fun j => decide (j = i))

def edges (H : Table n m ℝ) (U : Assignment n m) (i : Fin B.k) :=
  Extend (Link B.dom H U) (fun j u => (j = i ∧ u ≠ i) ∨ (u = i ∧ j ≠ i))

theorem edges_symm (H : Table n m ℝ) (U : Assignment n m) (i : Fin B.k)
    (a b : Port n m ⊕ Fin B.k) :
    B.edges H U i a b → B.edges H U i b a := by
  cases a <;> cases b
  · exact Link.symm
  · exact False.elim
  · exact False.elim
  · exact Or.symm

theorem edges_ne (H : Table n m ℝ) (U : Assignment n m) (i : Fin B.k)
    (a b : Port n m ⊕ Fin B.k) :
    B.edges H U i a b → a ≠ b := by
  rintro h rfl
  cases a with
  | inl p => exact Link.ne h rfl
  | inr j =>
    change (j = i ∧ j ≠ i) ∨ (j = i ∧ j ≠ i) at h
    rcases h with e | e <;> exact e.2 e.1

theorem bits_leg (H : Table n m ℝ) (U : Assignment n m) (i : Fin B.k)
    {p q : Port n m} {l : ℕ}
    (leg : Leg W.rev (fun z => B.outside z ∧ aligned W U z) (Link B.dom H U) p q l) :
    Leg B.centerMate (fun z => B.bits U i z = B.bits U i (B.centerMate z))
      (B.edges H U i) (.inl p) (.inl q) l := by
  induction leg with
  | last e => exact .last e
  | @cons a b _ _ e good _ ih =>
    refine Leg.cons (q := Sum.inl b) e ?_ ?_
    · rw [B.centerMate_outside good.1]
      exact good.2
    rw [B.centerMate_outside good.1]
    exact ih

theorem bits_target (U : Assignment n m) (i : Fin B.k)
    (marks : ∀ j, U (B.C.left j).1 (B.C.left j).2 = true ↔ j = i)
    {a : Port n m} (off : B.outside a)
    (rest : ∀ z, B.outside z → z ∈ otherFaults W U a → z ∈ D) :
    ∀ z, B.bits U i z ≠ B.bits U i (B.centerMate z) →
      z ≠ .inl a → z ≠ B.centerMate (.inl a) →
      ∃ p, z = .inl p ∧ B.outside p ∧ p ∈ D := by
  have eq (j) : U (B.C.left j).1 (B.C.left j).2 = decide (j = i) := by
    exact Bool.eq_iff_iff.mpr (by simp [marks j])
  rintro (p | j) bad ne ne'
  · by_cases used : FirstCut.used B.C p
    · rcases used with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · rw [B.centerMate_mark] at bad
        exact (bad (eq j)).elim
      rw [B.centerMate_retired] at bad
      exact (bad rfl).elim
    have hp := (B.outside_iff_unused p).mpr used
    rw [B.centerMate_outside hp] at bad
    rw [B.centerMate_outside off] at ne'
    refine ⟨p,rfl,hp,rest p hp (Finset.mem_sdiff.mpr ⟨(mem_faults W U p).mpr bad,?_⟩)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact not_or.mpr ⟨fun h => ne (by rw [h]),fun h => ne' (by rw [h])⟩
  · exact (bad (eq j).symm).elim

section
variable {F : Table n m ℚ} {d π σ : Port n m → ℝ} {fee : ℝ}
    (B : FirstCycle W S (perturb F (d+π)) D)

theorem bits_generic {U : Assignment n m}
    (ind : IndependentOn Finset.univ d) (anti : ∀ p, π (W.rev p) = -π p)
    (skew : ∀ p, σ (W.rev p) = -σ p)
    (hzero : ∀ i, σ (B.C.left i) = 0 ∧ σ (B.C.right i) = 0)
    (hu : ∀ v, MaxWord (B.dom v) (B.adjusted σ fee v) (U v)) (i : Fin B.k) :
    Generic (B.edges (B.adjusted σ fee) U i)
      (fun z => CycleOdd.sgn (B.bits U i z)) B.centerMate := by
  let t (j : Fin B.k) : ℤ := if j = i then -1 else 1
  have eq : (fun z => CycleOdd.sgn (B.bits U i z)) = Sum.elim (portSign U) t := by
    funext z
    cases z with
    | inl p => rfl
    | inr j => simp [bits,CycleOdd.sgn,t]
  rw [eq]
  refine adjoin_generic B.exteriorMate_left ?_ (B.active_generic ind anti skew hzero hu)
  rintro j u (⟨rfl,ne⟩ | ⟨rfl,ne⟩) <;> simp [t,ne]

end
end TriangleFree.Search.FirstCycle
