-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CountedCode
public import TriangleFree.CountedSections
public import TriangleFree.DigitsFactor

@[expose] public section

namespace TriangleFree
namespace Counted
variable {m : ℕ}

theorem output_length (calls : List (Call m)) (code : Call m → List Bool) (b : ℕ)
    (bound : ∀ c ∈ calls, (code c).length ≤ 1 + c.sectionCount * (3 + 4*b)) :
    (calls.flatMap code).length ≤ calls.length + sections calls * (3 + 4*b) := by
  induction calls with
  | nil => simp
  | cons c calls ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have sec : sections (c :: calls) = c.sectionCount + sections calls := rfl
    rw [sec,add_mul]
    have now := bound c List.mem_cons_self
    have later := ih (fun q h => bound q (List.mem_cons_of_mem _ h))
    omega

theorem optimize_output {S : Finset (Word m)} {solve : Solver m} {M : Word m} {w : Vec m}
    (ok : Valid S w solve) (start : M ∈ S) (k : ℕ) (code : Call m → List Bool) (b : ℕ)
    (bound : ∀ c, c.Legal S solve → (code c).length ≤ 1 + c.sectionCount * (3 + 4*b)) :
    ((optimize solve M k).2.flatMap code).length ≤ k * (m + 4 + 4*b) := by
  refine (output_length _ code b (fun c h => bound c (optimize_legal ok start k c h))).trans ?_
  refine (Nat.add_le_add (optimize_bound _ _ _) (Nat.mul_le_mul_right _
    (optimize_sections _ _ _))).trans ?_
  exact le_of_eq (by ring)

theorem output_poly (n m B : ℕ) :
    rounds m * (m + 4 + 4 * (B + m.log2 + 4)) ≤ 40 * (n+m+B+1)^4 := by
  let N := n+m+B+1
  have term : m + 4 + 4 * (B + m.log2 + 4) ≤ 20 * N := by
    have := Nat.log2_le_self m
    omega
  have count : rounds m ≤ 2*N^3 := (rounds_cubic m).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact (Nat.mul_le_mul count term).trans (le_of_eq (by unfold N; ring))

end Counted

namespace Graph
open Counted
variable {n m d r : ℕ} (G : Graph n m) (L : Word m → Lift m d r) (o : Oracle) (w : Vec m)

theorem replyCode_bits_of (b : ℕ)
    (fit : ∀ M ∈ G.family, ∀ v ask, G.oracleReply o M (L M) w = some (v,ask) → FitsBits v b)
    (c : Call m) (hc : c.Legal G.family (fun M => G.oracleReply o M (L M) w)) :
    (G.replyCode L o w c).length ≤ 1 + c.sectionCount * (3 + 4*b) := by
  cases c with
  | faceLP => simp [replyCode,Call.sectionCount]
  | sectionLP M =>
    rw [replyCode,Call.sectionCount,one_mul]
    cases ans : o.max (G.normalLP M (L M) w) with
    | none => simp [maxCode]
    | some v =>
      have hv := fit M hc v (fun Z => o.check (G.faceLP M (L M) w v Z))
        (by rw [oracleReply,ans]; rfl)
      rw [maxCode,List.length_cons,encodeRat_length_eq]
      have := hv.bound
      omega

theorem replyCode_bits (ok : Valid G.family w (fun M => G.oracleReply o M (L M) w))
    (c : Call m) (hc : c.Legal G.family (fun M => G.oracleReply o M (L M) w)) :
    (G.replyCode L o w c).length ≤ 1 + c.sectionCount * (3 + 4*weightBits w) := by
  refine G.replyCode_bits_of L o w _ ?_ c hc
  intro M hm v ask h
  obtain ⟨_,hx,hr⟩ := ok M hm
  simp only [h] at hr
  exact reply_bits hx hr

theorem factor_replyCode_bits (ok : Valid G.family (G.factorWeights w)
    (fun M => G.oracleReply o M (L M) (G.factorWeights w)))
    (c : Call m) (hc : c.Legal G.family (fun M => G.oracleReply o M (L M) (G.factorWeights w))) :
    (G.replyCode L o (G.factorWeights w) c).length ≤
      1 + c.sectionCount * (3 + 4*(weightBits w + m.log2 + 4)) := by
  refine G.replyCode_bits_of L o _ _ ?_ c hc
  intro M hm v ask h
  obtain ⟨_,hx,hr⟩ := ok M hm
  simp only [h] at hr
  exact G.factor_reply_bits hx hr

end Graph
end TriangleFree
