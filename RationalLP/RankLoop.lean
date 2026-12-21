-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankSize
public import RationalLP.RankProgress

@[expose] public section

/-! The search stops changing the state when the query succeeds.
The guard keeps the state small on every input. It never discards
an update on a valid input. -/
namespace RationalLP.Strict
open Turing.MultiTapeTM Matrix

abbrev Query := List ℤ → Bool × List ℤ
abbrev storeCode := encProd (encList (encList encIntBin)) (encList encIntBin)

def update (query : Query) (m N : ℕ) (s : State) : State :=
  let ans := query (priceVec s)
  let next := move N s ans.2
  if ans.1 then s else
  if decide ((storeCode next).length ≤ limit m N) then next else s

def iterateState (query : Query) (m N t : ℕ) : State :=
  (update query m N)^[t] (start m)

def search (query : Query) (m L : ℕ) : List ℤ :=
  let N := rounds m L
  let ans := query (priceVec (iterateState query m N (N^2)))
  if ans.1 then ans.2 else []

theorem iterate_length (query : Query) (m N t : ℕ) :
    (storeCode (iterateState query m N t)).length ≤ limit m N := by
  induction t with
  | zero =>
    simp only [iterateState,Function.iterate_zero_apply,start_eq]
    exact fits_size (Nat.zero_le _) (fits_init m N)
  | succ t ih =>
    rw [iterateState,Function.iterate_succ_apply']
    unfold update
    dsimp only
    split
    · exact ih
    split
    · exact of_decide_eq_true (by assumption)
    · exact ih


variable {m : ℕ} {R : (Fin m → ℤ) → Prop} {accept : List ℤ → Prop} {query : Query}

/-- On success, the procedure returns an application-specific certificate.
On failure it gives one row with a nonpositive dot product. -/
def Replies (R : (Fin m → ℤ) → Prop) (accept : List ℤ → Prop) (query : Query) : Prop :=
  ∀ p : Fin m → ℤ, (∃ l, query (List.ofFn p) = (true,l) ∧ accept l) ∨
    ∃ a, R a ∧ query (List.ofFn p) = (false,List.ofFn a) ∧ a ⬝ᵥ p ≤ 0

/-- Either the query has succeeded or the entire prefix is a
sequence of failures in the sense of the determinant argument. -/
private theorem iterate_spec
    (oracle : Replies R accept query)
    {N t : ℕ} (ht : t ≤ N^2) :
    ∃ (A : Matrix (Fin m) (Fin m) ℤ) (y : Fin m → ℤ),
      iterateState query m N t = pack A y ∧ Fits N t A y ∧
      ((query (List.ofFn (y ᵥ* A))).1 = true ∨ Failures R N t A y) := by
  induction t with
  | zero =>
    exact ⟨1,0,start_eq m,fits_init m N,.inr .start⟩
  | succ t ih =>
    obtain ⟨A,y,hs,sz,h⟩ := ih (by omega)
    rw [show iterateState query m N (t+1) = update query m N (iterateState query m N t)
      from Function.iterate_succ_apply' _ _ _,hs]
    unfold update
    rw [priceVec_eq]
    rcases oracle (y ᵥ* A) with ⟨_,ok,_⟩|⟨M,feas,ans,bad⟩
    · rw [ok]
      exact ⟨A,y,rfl,fits_keep sz,.inl (by rw [ok])⟩
    · rw [ans] at h ⊢
      have prev := h.resolve_left (by simp)
      have next := fits_step sz (M)
      have small := fits_size ht next
      simp only [Bool.false_eq_true,ite_false,move_eq,decide_eq_true_eq]
      rw [ite_eq_left small]
      exact ⟨_,_,rfl,next,.inr (.step prev feas bad)⟩


/-- A uniform strict-feasibility algorithm. No enumeration or cardinality
bound on the family of rows is required. -/
theorem search_spec (oracle : Replies R accept query) (L : ℕ) :
    accept (search query m L) ∨ (search query m L = [] ∧ ¬ Small R L) := by
  obtain ⟨A,y,hs,_,h⟩ := iterate_spec oracle (N := rounds m L) le_rfl
  unfold search
  dsimp only
  rw [hs,priceVec_eq]
  rcases oracle (y ᵥ* A) with ⟨l,ok,good⟩|⟨a,feas,ans,_⟩
  · rw [ok]
    exact .inl good
  · rw [ans] at h ⊢
    refine .inr ⟨rfl,?_⟩
    by_cases hm : 0 < m
    · exact (h.resolve_left (by simp)).exhausted hm
    · rintro ⟨p,_,_,_,good⟩
      have ha : a = 0 := by ext i; have := i.isLt; omega
      have hpos := (good a feas).1
      simp [ha] at hpos

end RationalLP.Strict
