-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexTerms
public import TriangleFree.IndexSize

@[expose] public section

/-! Materializing the auxiliary block by row plans. The comparison count is
for this explicit list implementation. Evaluating a screen, generating the
tables and comparing the data inside two cells have separate costs. -/
namespace TriangleFree
namespace Query.Table
variable {V A : Type} [DecidableEq V] [DecidableEq A] {m k : ℕ}

def materialize (X : Table V) (Y : Table A) (D : Spec V A m) (M : Word m) (k : ℕ)
    (accept : Finset (V × A) → Bool) : List (List ℚ) :=
  (X.rows Y k m).entries.map fun r =>
    let terms := (Y.plan D M accept r).2
    (X.columns Y k).tabulate terms

def comparisons (X : Table V) (Y : Table A) (D : Spec V A m) (M : Word m) (k : ℕ)
    (accept : Finset (V × A) → Bool) : ℕ :=
  ((X.rows Y k m).entries.map fun r =>
    (X.columns Y k).entries.length * (Y.plan D M accept r).2.length).sum

variable (X : Table V) (Y : Table A) (D : Spec V A m) (M : Word m)
    (k : ℕ) (accept : Finset (V × A) → Bool)

theorem materialize_eq :
    X.materialize Y D M k accept =
      List.ofFn (fun i => List.ofFn ((X.matrix Y D M k accept).auxRow i)) := by
  conv_lhs => rw [materialize,← List.ofFn_get (X.rows Y k m).entries,List.map_ofFn]
  exact congrArg List.ofFn (funext fun _ => tabulate_eq _ _ _ _ _ _)

theorem comparisons_le :
    X.comparisons Y D M k accept ≤
      (X.rows Y k m).entries.length * (X.columns Y k).entries.length * (Y.entries.length + 1) := by
  have bound (r : Row V A k m) (_ : r ∈ (X.rows Y k m).entries) :=
    Nat.mul_le_mul_left (X.columns Y k).entries.length (Y.plan_length D M accept r)
  apply (List.sum_le_sum bound).trans
  rw [List.map_const', List.sum_replicate_nat, mul_assoc]

theorem plan_unit {r : Row V A k m} {t : Term V A k} (h : t ∈ (Y.plan D M accept r).2) :
    SmallEntry 1 t.1 := by
  have one := SmallEntry.one (by decide : 0 < 1)
  have signed (b : Bool) : SmallEntry 1 (dir b) := by
    cases b
    · exact one
    exact one.neg
  rcases r with (s|s|⟨s,v,b⟩|⟨i,b⟩) <;> simp only [plan] at h
  · rw [List.mem_singleton.mp h]
    exact one.neg
  · split at h
    · contradiction
    rw [List.mem_singleton.mp h]
    exact one
  · split at h
    · rcases List.mem_cons.mp h with rfl|h
      · exact (signed b).neg
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact signed b
    contradiction
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    apply SmallEntry.neg
    apply Query.dir_entry
    cases D.pick i a <;> cases M i <;> simp only [bit,↓reduceIte,Bool.false_eq_true,
      sub_zero,zero_sub,sub_self]
    · exact SmallEntry.zero _
    · exact one.neg
    · exact one
    · exact SmallEntry.zero _

omit [DecidableEq V] [DecidableEq A] in
theorem sum_unit (xs : List ℚ) (u : ∀ x ∈ xs, SmallEntry 1 x) :
    SmallEntry xs.length xs.sum := by
  induction xs with
  | nil => exact SmallEntry.zero _
  | cons x xs ih =>
    obtain ⟨a,ea,ha⟩ := u x List.mem_cons_self
    obtain ⟨b,eb,hb⟩ := ih (fun y hy => u y (List.mem_cons_of_mem _ hy))
    refine ⟨a+b,by rw [Int.cast_add,ea,eb,List.sum_cons],?_⟩
    rw [List.length_cons]
    have := abs_add_le a b
    omega

/-- All intermediate sums, including any prefix or suffix, have small
integral coefficients. -/
theorem partial_bound (r : Row V A k m) (s : Cell V A k) (xs : List (Term V A k))
    (sub : xs.Sublist (Y.plan D M accept r).2) :
    SmallEntry (Y.entries.length + 1) (xs.map (contribution s)).sum := by
  refine (sum_unit _ ?_).mono (by rw [List.length_map]; exact sub.length_le.trans (Y.plan_length _ _ _ _))
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  unfold contribution
  split
  · exact Y.plan_unit D M k accept (sub.subset ht)
  · exact SmallEntry.zero _

end Query.Table

namespace Graph
open Query
set_option synthInstance.maxSize 1024
variable {n m k : ℕ} (G : Graph n m) (M : Word m) (accept : Finset (Fin n × Star m) → Bool)

theorem indexedComparisons_poly (hk : 0 < k) :
    (Table.fin n).comparisons (starTable m) (G.starSpec (G.Screen M)) M k accept ≤
      (8*26245*26244^(2*k)) * (n+m+1)^(10*k+5) := by
  have answers : (starTable m).entries.length + 1 ≤ 26245 * (n+m+1)^4 := by
    have le : (m+1)^4 ≤ (n+m+1)^4 := Nat.pow_le_pow_left (by omega) _
    have pos : 0 < (n+m+1)^4 := by positivity
    have := starTable_length m
    omega
  have table : indexedRows n m k * indexedDim n m k ≤
      (8*26244^(2*k)) * (n+m+1)^(10*k+1) :=
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ m)).trans (indexedSize_poly n m hk)
  refine (Table.comparisons_le _ _ _ _ _ _).trans ((Nat.mul_le_mul table answers).trans ?_)
  exact le_of_eq (by ring)

end Graph
end TriangleFree
