-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BoundedDual
public import TriangleFree.CertRates

@[expose] public section

/-!
One rational certificate exposes the entire optimal face on feasible
assignments. Delete rows of fee zero, then use complementary slackness
to see that every optimum meets each remaining row with equality.
-/
namespace TriangleFree.Dual

variable {n m : ℕ} {W : Wires n m} {D : Domain n m} {F : Table n m ℚ}
    {R : Family n m} {A : Assignment n m}

theorem Tight.restrict {C : Certificate W D F R} (h : Tight C A) :
    ∃ S ⊆ R, ∃ E : Certificate W D F S, (∀ r ∈ S, 0 < E.fee r) ∧ Tight E A := by
  let S := R.filter fun r => 0 < C.fee r
  have sub : S ⊆ R := Finset.filter_subset _ _
  have eq : priced F S C.price C.fee = priced F R C.price C.fee := by
    funext v U
    unfold priced
    congr 1
    apply Finset.sum_subset sub
    intro r hr out
    have le : C.fee r ≤ 0 := le_of_not_gt fun pos => out (Finset.mem_filter.mpr ⟨hr,pos⟩)
    rw [le.antisymm (C.nonneg r hr),zero_mul]
  let E : Certificate W D F S :=
    ⟨C.price,C.fee,C.cap,C.anti,fun _ hr => C.nonneg _ (sub hr),
      fun v U hu => by rw [eq]; exact C.localBound v U hu⟩
  refine ⟨S,sub,E,fun _ hr => (Finset.mem_filter.mp hr).2,h.feasible,
    fun _ hr => h.rows _ (sub hr),fun v => ?_⟩
  exact (congrFun (congrFun eq v) (A v)).trans (h.gates v)

theorem Certificate.tight_of_value (C : Certificate W D F R) (valid : ValidRows W R)
    (pos : ∀ r ∈ R, 0 < C.fee r) (feas : Feasible W D A)
    (value : eval A F = bound C) : Tight C A := by
  have rows : ∀ r ∈ R, eval A (rowScore r) = (1 : ℚ) := by
    have le := charged_bound C (local_point feas)
    simp only [expect_point feas.1,← value,add_le_iff_nonpos_right] at le
    have nn (r) (hr : r ∈ R) : 0 ≤ C.fee r * (eval A (rowScore r) - 1) :=
      mul_nonneg (pos r hr).le (sub_nonneg.mpr (row_valid (valid.2 r hr) feas.2))
    have all := (Finset.sum_eq_zero_iff_of_nonneg nn).mp (le.antisymm (Finset.sum_nonneg nn))
    exact fun r hr => sub_eq_zero.mp ((mul_eq_zero.mp (all r hr)).resolve_left (pos r hr).ne')
  refine ⟨feas,rows,?_⟩
  have eq := expect_priced (local_point feas) F R C.anti C.fee
  simp only [expect_point feas.1] at eq
  have right : ∑ r ∈ R, C.fee r * eval A (rowScore r) = ∑ r ∈ R, C.fee r :=
    Finset.sum_congr rfl fun r hr => by rw [rows r hr,mul_one]
  rw [right,value,bound,sub_add_cancel] at eq
  have nn (v : Fin n) (_ : v ∈ Finset.univ) :
      0 ≤ C.cap v - priced F R C.price C.fee v (A v) :=
    sub_nonneg.mpr (C.localBound _ _ (feas.1 v))
  have all := (Finset.sum_eq_zero_iff_of_nonneg nn).mp
    (by rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr eq.symm)
  exact fun v => (sub_eq_zero.mp (all v (Finset.mem_univ _))).symm

/-- A single laminar family of at most n m rows and a common system
of rational prices, fees and caps for all optimal assignments. -/
theorem rational_certificate (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D A) :
    ∃ (R : Family n m) (C : Certificate W D F R), R.card ≤ n*m ∧ ValidRows W R ∧
      (∀ r ∈ R, 0 < C.fee r) ∧ (∃ B, Tight C B) ∧
      ∀ B, Feasible W D B → (Tight C B ↔ ∀ U, Feasible W D U → eval U F ≤ eval B F) := by
  obtain ⟨H,Y,size,_,dual⟩ := Search.bounded_dual exchange feas
  obtain ⟨T,sub,_,_,cert⟩ := dual.rates
  obtain ⟨S,inc,C,pos,tight⟩ := cert.restrict
  have keep := inc.trans sub
  have valid : ValidRows W S :=
    ⟨fun _ hr _ hx _ hs _ hy => dual.1.1 _ (keep hr) _ hx _ (keep hs) _ hy,
      fun _ hr => dual.1.2 _ (keep hr)⟩
  refine ⟨S,C,(Finset.card_le_card keep).trans size,valid,pos,⟨Y,tight⟩,fun B good => ⟨?_,?_⟩⟩
  · exact fun best _ ok => (tight_bound valid best).optimal ok
  intro best
  exact C.tight_of_value valid pos good
    ((le_antisymm (dual.optimal good) (best Y dual.2.1)).trans (tight_value tight))

end TriangleFree.Dual
