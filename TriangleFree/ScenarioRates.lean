-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarOutcome

@[expose] public section

/-! Marginalizing over one star recovers the expected change in its
degree. Pairwise agreement suffices even for edges read at the other end. -/
namespace TriangleFree.Graph
open Query Finset
open scoped Classical
variable {n m k : ℕ} (G : Graph n m) {M : Word m} {test : StarTest n m}
    {P : Law (Fin n) (Star m) k}

private theorem conditional_incidence (hk : 3 ≤ k) (sound : Sound (G.starSpec test) P)
    (v : Fin n) (a : Star m) :
    dot (G.incidence v) (P.conditional (G.starSpec test) M {(v,a)}) =
      dot (G.incidence v) (diff M (fun i => decide (i ∈ a.1.val))) * P.mass {(v,a)} := by
  have hs : ({(v,a)} : Finset _).card < k := by rw [card_singleton]; omega
  rw [dot,dot,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hv : (G.edge i).1 = v ∨ (G.edge i).2 = v
  · rw [mul_assoc]
    apply congrArg (G.incidence v i * ·)
    rw [Law.conditional,← P.step _ hs ((G.starSpec test).read i),mul_sum]
    apply sum_congr rfl
    intro b _
    let s : Finset (Fin n × Star m) := insert ((G.edge i).1,b) {(v,a)}
    have size : s.card ≤ k := (card_insert_le _ _).trans hs
    rcases (P.nonneg s size).eq_or_lt with zero|pos
    · change _ * P.mass s = _ * P.mass s
      rw [← zero,mul_zero,mul_zero]
    · have eq := (sound _ size pos).1.1.consensus (P.coherent_positive size pos) i
        (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) (.inl rfl) hv
      have read : (G.starSpec test).pick i b = decide (i ∈ a.1.val) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [starSpec,decide_eq_true_eq] using eq
      rw [read]
      rfl
  · simp [incidence,hv]

theorem gain_degree (hk : 3 ≤ k) (sound : Sound (G.starSpec test) P)
    (v : Fin n) (d : ℚ) (fixed : ∀ a, 0 < P.mass {(v,a)} → (a.1.val.card : ℚ) = d) :
    dot (G.incidence v) (gain (G.starSpec test) M P.mass) = d - G.degree M v := by
  have sum : (∑ a, P.conditional (G.starSpec test) M {(v,a)}) =
      gain (G.starSpec test) M P.mass :=
    P.conditional_step _ M (s := ∅) (by rw [card_empty]; omega) v
  have unit : (∑ a, P.mass {(v,a)}) = 1 :=
    (P.step ∅ (by rw [card_empty]; omega) v).trans P.unit
  calc
    _ = ∑ a, dot (G.incidence v) (P.conditional (G.starSpec test) M {(v,a)}) := by
      rw [← sum]
      simp only [dot,Finset.sum_apply,mul_sum]
      rw [sum_comm]
    _ = ∑ a, (d - G.degree M v) * P.mass {(v,a)} := by
      apply sum_congr rfl
      intro a _
      rw [G.conditional_incidence hk sound v a,dot_diff]
      have size : ({(v,a)} : Finset _).card ≤ k := by rw [card_singleton]; omega
      rcases (P.nonneg _ size).eq_or_lt with zero|pos
      · rw [← zero,mul_zero,mul_zero]
      have edges : G.starEdges (fun i => decide (i ∈ a.1.val)) v = a.1.val := by
        ext i
        rw [mem_starEdges,decide_eq_true_eq]
        exact ⟨And.right,fun h => ⟨(sound _ size pos).1.1.incident v a (mem_singleton_self _) i h,h⟩⟩
      have actual := G.card_starEdges (fun i => decide (i ∈ a.1.val)) v
      rw [edges,fixed a pos] at actual
      rw [actual]
      rfl
    _ = _ := by rw [← mul_sum,unit,mul_one]

end TriangleFree.Graph
