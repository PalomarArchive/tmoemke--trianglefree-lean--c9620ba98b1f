-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DoubleMarginal

@[expose] public section

/-! If reading a specified set of questions determines a feasible output
under every positive transcript, then the edge marginals have a common
probability distribution on feasible outputs. Only one more question is
needed to test each coordinate. -/
namespace TriangleFree.Query.Law

open Finset
variable {V A : Type} [DecidableEq V] [DecidableEq A] [Fintype A]
  {k m : ℕ} (P : Law V A k) (D : Spec V A m) {M : Word m} {S : Finset (Word m)}

theorem conditional_mix (hm : M ∈ S) (C : Finset V) (s : Finset (V × A))
    (size : s.card + C.card < k)
    (determines : ∀ t : Finset (V × A), s ⊆ t → t.card < k → 0 < P.mass t →
      (∀ v ∈ C, ∃ a, (v,a) ∈ t) → ∃ N ∈ S, ∀ i a,
        0 < P.mass (insert (D.read i,a) t) → D.pick i a = N i) :
    ∃ μ : Word m → ℚ, (∀ X ∈ S, 0 ≤ μ X) ∧ (∑ X ∈ S, μ X) = P.mass s ∧
      P.conditional D M s = mix S M μ := by
  classical
  induction C using Finset.induction_on generalizing s with
  | empty =>
    have hs : s.card < k := by simpa using size
    obtain ⟨N,hn,forced⟩ : ∃ N ∈ S, 0 < P.mass s → ∀ i a,
        0 < P.mass (insert (D.read i,a) s) → D.pick i a = N i := by
      by_cases pos : 0 < P.mass s
      · obtain ⟨N,hn,hN⟩ := determines s (Subset.refl _) hs pos (by simp)
        exact ⟨N,hn,fun _ => hN⟩
      · exact ⟨M,hm,fun h => (pos h).elim⟩
    refine ⟨fun X => if X = N then P.mass s else 0, ?_, by simp [hn], ?_⟩
    · intro X _
      dsimp only
      split
      · exact P.nonneg _ hs.le
      · exact le_rfl
    · rw [P.conditional_forced D M hs forced]
      funext i
      simp [mix, hn]
  | @insert v C hv ih =>
    rw [card_insert_of_notMem hv] at size
    have step (a : A) := ih (insert (v,a) s)
      (by have := card_insert_le (v,a) s; omega)
      (fun t sub ht pos reps => determines t (Subset.trans (subset_insert _ _) sub) ht pos
        (by
          intro u hu
          rcases mem_insert.mp hu with rfl|inside
          · exact ⟨a,sub (mem_insert_self ..)⟩
          · exact reps u inside))
    let f := fun a => (step a).choose
    have nonneg (a : A) := (step a).choose_spec.1
    have total (a : A) : (∑ X ∈ S, f a X) = P.mass (insert (v,a) s) :=
      (step a).choose_spec.2.1
    have decomp (a : A) : P.conditional D M (insert (v,a) s) = mix S M (f a) :=
      (step a).choose_spec.2.2
    refine ⟨fun X => ∑ a, f a X, fun X hx => sum_nonneg (fun a _ => nonneg a X hx), ?_, ?_⟩
    · rw [sum_comm]
      simp only [total, P.step s (by omega) v]
    · rw [← P.conditional_step D M (by omega) v]
      funext i
      simp only [Finset.sum_apply, decomp, mix, sum_mul]
      rw [sum_comm]

theorem gain_mix (hm : M ∈ S) (C : Finset V) (size : C.card < k)
    (determines : ∀ t : Finset (V × A), t.card < k → 0 < P.mass t →
      (∀ v ∈ C, ∃ a, (v,a) ∈ t) → ∃ N ∈ S, ∀ i a,
        0 < P.mass (insert (D.read i,a) t) → D.pick i a = N i) :
    ∃ μ : Word m → ℚ, (∀ X ∈ S, 0 ≤ μ X) ∧ (∑ X ∈ S, μ X) = 1 ∧
      gain D M P.mass = mix S M μ := by
  simpa only [conditional_empty, P.unit] using
    P.conditional_mix D hm C ∅ (by simpa) (fun t _ => determines t)

end TriangleFree.Query.Law
