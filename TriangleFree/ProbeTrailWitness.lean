-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeTrailMass

@[expose] public section

/-! Terminal-free trails have the reference word, hence a nonpositive
gain bound when treated singly. The trails with terminals can be grouped
separately, conditional on the observation and the laminar family. -/
namespace TriangleFree.Trails
open Finset TriangleFree.Dual
variable {E J : Type} [DecidableEq E] {m : ℕ} {f g : E → Fin m} {I : Finset E}
  {D : Finset (Word m)} {F : Word m → ℚ} {M : Word m} {credit : ℚ}

theorem Pays.with_closed (h : Pays f g I D M F credit) (K : Finset J)
    (gain : J → ℚ) (closed : ∀ i ∈ K, ∃ X ∈ D, (∀ a, parity {a} X = parity {a} M) ∧
      gain i ≤ F X - F M) :
    Pays f g I D M F (credit + ∑ i ∈ K, gain i) := by
  have le : ∑ i ∈ K, gain i ≤ 0 := by
    refine sum_nonpos fun i hi => ?_
    obtain ⟨X,_,eq,lower⟩ := closed i hi
    have same : X = M := by
      funext a
      have test := eq a
      simp only [parity,sum_singleton] at test
      cases x : X a <;> cases y : M a <;> simp [x,y] at test ⊢
    simpa [same] using lower
  intro L hl B p
  obtain ⟨Z,hZ,pay⟩ := h L hl B p
  exact ⟨Z,hZ,(add_le_of_nonpos_right le).trans pay⟩

end TriangleFree.Trails

namespace TriangleFree.Dual
variable {n m : ℕ} {W : Wires n m} {S : Domain n m} {A : Assignment n m}
    {F : Table n m ℚ} {C Ω : Type*} [Fintype Ω] (P : Observations W C Ω)
    {c : Fin n → ℚ} {v : Fin n} {a : C}

theorem Observations.trailWitness {E : Type} [DecidableEq E]
    (seen : ∀ i, (v,i) ∈ P.visible a) (credit : Ω → ℚ)
    (pays : c v ≤ ∑ x, P.mass a x * credit x)
    (data : ∀ x, 0 < P.mass a x → ∃ (I : Finset E) (f g : E → Fin m),
      (∀ i, P.signal a x (v,i) = (Trails.net f g I {i} : ℚ)) ∧
        Trails.Pays f g I (S v) (A v) (F v) (credit x)) : P.Witness S A F c v := by
  refine ⟨a,credit,seen,pays,?_⟩
  intro x pos L lam
  obtain ⟨I,f,g,eq,valid⟩ := data x pos
  obtain ⟨μ,nn,cuts,lower⟩ := Trails.Pays.masses valid lam
  refine ⟨μ,nn,?_,lower⟩
  intro T ht
  simp only [cuts T ht, Observations.total, eq]

end TriangleFree.Dual
