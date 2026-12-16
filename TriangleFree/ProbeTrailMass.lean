-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ProbeTrailParity

@[expose] public section

/-! A unit atom for each group of trails gives the required conic masses.
Repeated resulting words are added. Closed trails without any terminal
are a separate family of singleton groups with unchanged word. -/
namespace TriangleFree.Trails
open Finset TriangleFree.Dual
variable {E : Type} [DecidableEq E] {m : ℕ} {f g : E → Fin m} {I : Finset E}
  {D : Finset (Word m)} {F : Word m → ℚ} {M : Word m} {credit : ℚ}

/-- The chosen words for the groups must be feasible and cover the
total credit. Individual values need not split as sums over trails. -/
def Pays (f g : E → Fin m) (I : Finset E) (D : Finset (Word m)) (M : Word m)
    (F : Word m → ℚ) (credit : ℚ) : Prop :=
  ∀ L, Compatible L → ∀ B, Groups f g I L B → ∃ Z : Finset E → Word m,
    (∀ J ∈ B, Z J ∈ D ∧ Realizes f g J M (Z J)) ∧ credit ≤ ∑ J ∈ B, (F (Z J) - F M)

theorem Pays.masses (h : Pays f g I D M F credit) {L : Finset (Node m)} (lam : Compatible L) :
    ∃ μ : Word m → ℚ, (∀ X ∈ D, 0 ≤ μ X) ∧
      (∀ T ∈ L, ∑ X ∈ D, μ X * marked T M X = |∑ i ∈ T, (net f g I {i} : ℚ)|) ∧
      credit ≤ ∑ X ∈ D, μ X * (F X - F M) := by
  obtain ⟨B,hB⟩ := grouping f g I lam
  obtain ⟨Z,hZ,pay⟩ := h L lam B hB
  let μ (X : Word m) : ℚ := ∑ J ∈ B, if X = Z J then 1 else 0
  have act (r : Word m → ℚ) : ∑ X ∈ D, μ X * r X = ∑ J ∈ B, r (Z J) := by
    simp only [μ,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun J hJ => ?_
    simp [(hZ J hJ).1]
  refine ⟨μ,fun _ _ => sum_nonneg fun _ _ => ?_,?_,?_⟩
  · split <;> norm_num
  · intro T ht
    rw [act]
    exact hB.parity_count M Z (fun J hj => (hZ J hj).2) T ht
  · rw [act]
    exact pay

theorem pays_of_additive (cost : E → ℚ) (lower : credit ≤ ∑ i ∈ I, cost i)
    (works : ∀ L, Compatible L → ∀ J ⊆ I, Block f g L J →
      ∃ X ∈ D, Realizes f g J M X ∧ ∑ i ∈ J, cost i ≤ F X - F M) :
    Pays f g I D M F credit := by
  intro L lam B p
  have ex (J : Finset E) : ∃ X, J ∈ B →
      (X ∈ D ∧ Realizes f g J M X) ∧ ∑ i ∈ J, cost i ≤ F X - F M := by
    by_cases hj : J ∈ B
    · obtain ⟨X,hx,test,score⟩ := works L lam J (p.subset hj) (p.blocks J hj)
      exact ⟨X,fun _ => ⟨⟨hx,test⟩,score⟩⟩
    · exact ⟨M,fun h => (hj h).elim⟩
  choose Z hZ using ex
  exact ⟨Z, fun J h => (hZ J h).1,
    lower.trans ((p.sum cost).symm.le.trans (sum_le_sum fun J h => (hZ J h).2))⟩

end TriangleFree.Trails
