-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.IndexMatrix
public import TriangleFree.EntryMatrix

@[expose] public section

/-! A tabulation strategy for the explicit matrix. Generate each row as a
list of signed contributions and scan that list for each column. The first
component of a row plan records the calls to the legality test. -/
namespace TriangleFree.Query.Table
open Finset
variable {V A : Type} [DecidableEq V] [DecidableEq A] {m k : ℕ}

abbrev Term (V A : Type) (k : ℕ) := ℚ × Cell V A k

def plan (Y : Table A) (D : Spec V A m) (M : Word m) (accept : Finset (V × A) → Bool) :
    Row V A k m → List (Cell V A k) × List (Term V A k)
  | .inl s => ([],[(-1,s)])
  | .inr (.inl s) => ([s],if accept s.val then [] else [(1,s)])
  | .inr (.inr (.inl (s,v,b))) => ([],if s.val.card < k then
      (-dir b,s) :: Y.entries.map (fun a => (dir b,cell k (insert (v,a) s.val))) else [])
  | .inr (.inr (.inr (i,b))) => ([],Y.entries.map fun a =>
      (-(dir b * (bit (D.pick i a) - bit (M i))),cell k {(D.read i,a)}))

def contribution (s : Cell V A k) (t : Term V A k) : ℚ :=
  if t.2 = s then t.1 else 0

def tabulate (C : Table (Cell V A k)) (terms : List (Term V A k)) : List ℚ :=
  C.entries.map fun s => (terms.map (contribution s)).sum

variable (C : Table (Cell V A k)) (Y : Table A) (D : Spec V A m) (M : Word m)
    (accept : Finset (V × A) → Bool)

theorem plan_length (r : Row V A k m) :
    (Y.plan D M accept r).2.length ≤ Y.entries.length + 1 := by
  rcases r with (s|s|⟨s,v,b⟩|⟨i,b⟩)
  · simp [plan]
  · simp only [plan]
    split <;> simp
  · simp only [plan]
    split <;> simp
  · simp [plan]

theorem plan_screenings (X : Table V) (k : ℕ) :
    ((X.rows Y k m).entries.flatMap fun r => (Y.plan D M accept r).1) =
      (X.columns Y k).entries := by
  have nil {α β : Type} (l : List α) : (l.flatMap fun _ => ([] : List β)) = [] := by
    induction l <;> simp_all
  simp [rows,plus,List.flatMap_map,plan,nil]

theorem contribution_eq (s : Finset (V × A)) (q : ℚ) (j : Fin C.entries.length) :
    contribution (C.entries.get j) (q,cell k s) = q * C.point s j := by
  unfold contribution point
  simp

theorem plan_eval (r : Row V A k m) (j : Fin C.entries.length) :
    ((Y.plan D M accept r).2.map (contribution (C.entries.get j))).sum =
      C.entriesAux Y D M accept r j := by
  have asList (f : A → ℚ) : ∑ a ∈ Y.asSet, f a = (Y.entries.map f).sum := by
    have eq : Y.asSet = Y.entries.toFinset :=
      Finset.val_injective (by rw [List.toFinset_val,Y.nodup.dedup]; rfl)
    rw [eq,List.sum_toFinset f Y.nodup]
  have base (s : Cell V A k) (q : ℚ) :
      contribution (C.entries.get j) (q,s) = q * C.point s.val j := by
    simpa only [show cell k s.val = s from dite_eq_left s.property] using
      C.contribution_eq s.val q j
  rcases r with (s|s|⟨s,v,b⟩|⟨i,b⟩)
  · simp only [plan,entriesAux,List.map_singleton,List.sum_singleton,base,neg_one_mul,Pi.neg_apply]
  · simp only [plan,entriesAux]
    split <;> simp only [List.map_nil,List.sum_nil,Pi.zero_apply,List.map_singleton,List.sum_singleton,base,one_mul]
  · simp only [plan,entriesAux]
    split
    · simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
        contribution_eq,List.sum_map_mul_left,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
        Finset.sum_apply,asList]
      rw [base]
      ring
    · simp
  · simp only [plan,entriesAux,List.map_map,Function.comp_def,contribution_eq,
      Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,asList]
    simp only [← neg_mul, mul_assoc]
    rw [List.sum_map_mul_left,neg_mul]

theorem tabulate_eq (r : Row V A k m) :
    C.tabulate (Y.plan D M accept r).2 = List.ofFn (C.entriesAux Y D M accept r) := by
  conv_lhs => rw [tabulate,← List.ofFn_get C.entries,List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => C.plan_eval Y D M accept r j)

end TriangleFree.Query.Table
