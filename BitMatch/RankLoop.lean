-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankLoop
public import BitMatch.RankOracleCore

@[expose] public section

/-! The exact optimizer implements the strict-system query for all edge
incidence vectors, including an empty family or no edge coordinates. -/
namespace BitMatch.Rank
open TriangleFree TriangleFree.Strong
open RationalLP.Strict (Query search Small Replies)

variable {m : ℕ} {F : Word m → Prop} {x : Vec m} {query : Query}

def Answer (F : Word m → Prop) (x : Vec m) (l : List ℤ) : Prop :=
  (l = [] ∧ lift x ∈ hull F) ∨ ∃ (q : Fin m → ℤ) (b : ℤ),
    l = b :: List.ofFn q ∧ (∀ z ∈ hull F, z ⬝ᵥ castRow q ≤ (b : ℝ)) ∧
      (b : ℝ) < lift x ⬝ᵥ castRow q


theorem search_spec
    (oracle : ∀ p : Fin m → ℤ, QueryAnswer F x p (query (List.ofFn p)))
    {L : ℕ} (big : weightBits x + 1 ≤ L) :
    Answer F x (search query m L) := by
  let R (a : Fin m → ℤ) := ∃ M, F M ∧ a = row x M
  have reply : Replies R (Answer F x) query := by
    intro p
    rcases oracle p with ⟨q,b,ok,h⟩|⟨M,feas,ans,bad⟩
    · exact .inl ⟨_,ok,.inr ⟨q,b,rfl,h⟩⟩
    · exact .inr ⟨_,⟨M,feas,rfl⟩,ans,bad⟩
  refine (RationalLP.Strict.search_spec reply L).elim id ?_
  rintro ⟨eq,h⟩
  refine .inl ⟨eq,?_⟩
  by_contra out
  obtain ⟨p,hp,good⟩ := (strict_iff F x).mp out
  apply h
  refine ⟨p,2^L,by positivity,fun i => ?_,?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left (hp i) (by positivity)
  · rintro _ ⟨M,hM,rfl⟩
    refine ⟨lt_of_lt_of_le zero_lt_one (good _ hM),fun j => ?_⟩
    push_cast
    exact (row_bound x M j).trans_le (pow_le_pow_right₀ (by norm_num) big)

theorem Answer.membership {l : List ℤ} (h : Answer F x l) : l = [] ↔ lift x ∈ hull F := by
  rcases h with ⟨e,inside⟩|⟨_,_,e,valid,sep⟩
  · exact iff_of_true e inside
  · exact iff_of_false (by simp [e]) (fun inside => sep.not_ge (valid _ inside))

end BitMatch.Rank
