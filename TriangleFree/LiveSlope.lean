-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRoot

@[expose] public section

/-!
Count the charge of a center at its selected copy. On the doubled
set of incidences all prices are then skew, even on marked wires.
Only the root contributes to the derivative of the bound.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual
open scoped Classical

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {a : Port n m ⊕ Port n m}
    {bad : X.bits a ≠ X.bits (X.L.mate a)} {d : Port n m → ℝ}

noncomputable def velocity (d : Port n m → ℝ) : Port n m ⊕ Port n m → ℝ
  | .inl p => d p
  | .inr p => if X.L.marked p then -d p else 0

theorem velocity_skew (legal : X.L.Legal d) (z : Port n m ⊕ Port n m) :
    X.velocity d (X.L.mate z) = -X.velocity d z := by
  rcases z with p | p <;> by_cases hp : X.L.marked p
  · simp [Layout.mate,velocity,hp]
  · simp [Layout.mate,velocity,hp,(X.L.legal_iff.mp legal).2 p hp]
  · simp [Layout.mate,velocity,hp]
  · simp [Layout.mate,velocity,hp]

theorem velocity_sum (d : Port n m → ℝ) :
    ∑ z, X.velocity d z * asScalar (X.bits z) =
      (∑ v, pay (fun i => d (v,i)) (X.A v)) -
        ∑ g ∈ X.L.groups, ∑ p ∈ g, d p * asScalar (X.c p) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sub_eq_add_neg]
  congr 1
  let U := X.L.groups.biUnion id
  have eq : Finset.univ.filter X.L.marked = U := by
    ext p
    simp [U,Layout.marked]
  have sep : Set.PairwiseDisjoint (↑X.L.groups) (id : Finset (Port n m) → Finset (Port n m)) :=
    fun g hg h hh => X.L.apart g hg h hh
  change (∑ p, (if X.L.marked p then -d p else 0) * asScalar (X.c p)) = _
  simp only [ite_mul,zero_mul,neg_mul,← Finset.sum_filter,eq,Finset.sum_neg_distrib]
  rw [Finset.sum_biUnion sep]
  rfl

theorem live_slope (legal : X.L.Legal d)
    (root : ∀ z, (X.net a bad).Root z → X.bits z = true → X.velocity d z = -1)
    (target : ∀ z, (X.net a bad).Target z → X.velocity d z = 0) :
    (∑ v, pay (fun i => d (v,i)) (X.A v)) -
      ∑ g ∈ X.L.groups, ∑ p ∈ g, d p * asScalar (X.c p) = -1 := by
  rw [← X.velocity_sum]
  let f (z : Port n m ⊕ Port n m) :=
    if (X.net a bad).ok z then X.velocity d z * asScalar (X.bits z) else 0
  have anti (z) : f z + f (X.L.mate z) = 0 := by
    have e : (X.net a bad).ok (X.L.mate z) ↔ (X.net a bad).ok z :=
      (X.net a bad).paired z
    by_cases ok : (X.net a bad).ok z
    · have eq : X.bits z = X.bits (X.L.mate z) := ok
      unfold f
      rw [ite_eq_left ok,ite_eq_left (e.mpr ok),X.velocity_skew legal,eq,neg_mul,
        add_neg_cancel]
    simp only [f,e,ok,↓reduceIte,add_zero]
  have cancel : ∑ z, f z = 0 := by
    refine Finset.sum_ninvolution X.L.mate anti ?_ (fun _ => Finset.mem_univ _) X.L.mate_inv
    intro z h eq
    have t := anti z
    rw [eq] at t
    exact h (by linarith)
  have one : ∃! z, (X.net a bad).Root z ∧ X.bits z = true := by
    cases ea : X.bits a
    · have eb : X.bits (X.L.mate a) = true := by
        cases e : X.bits (X.L.mate a)
        · exact (bad (ea.trans e.symm)).elim
        · rfl
      refine ⟨_,⟨.inr rfl,eb⟩,?_⟩
      rintro z ⟨h,hz⟩
      change z = a ∨ z = X.L.mate a at h
      exact h.resolve_left (by rintro rfl; simp [ea] at hz)
    · refine ⟨a,⟨.inl rfl,ea⟩,?_⟩
      rintro z ⟨h,hz⟩
      change z = a ∨ z = X.L.mate a at h
      exact h.resolve_right (by rintro rfl; exact bad (ea.trans hz.symm))
  obtain ⟨u,⟨hu,on⟩,uniq⟩ := one
  have score (z) : X.velocity d z * asScalar (X.bits z) = f z - (if z = u then 1 else 0) := by
    by_cases eq : z = u
    · subst z
      simp [root u hu on,asScalar,on,f,hu.bad]
    rw [ite_eq_right eq,sub_zero]
    by_cases ok : (X.net a bad).ok z
    · exact (ite_eq_left ok).symm
    unfold f
    rw [ite_eq_right ok]
    by_cases hz : (X.net a bad).Root z
    · have off : X.bits z ≠ true := fun h => eq (uniq z ⟨hz,h⟩)
      simp [asScalar,off]
    rw [target z ⟨ok,hz⟩,zero_mul]
  simp only [score,Finset.sum_sub_distrib,cancel,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,zero_sub]

end TriangleFree.Search.Position
