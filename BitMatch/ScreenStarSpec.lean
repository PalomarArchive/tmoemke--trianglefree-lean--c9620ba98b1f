-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenBaseSpec
public import TriangleFree.FilterStar

@[expose] public section

/-! The two incidence lists in an answer are checked separately. For
each list the machine scans one answer for local feasibility, two for
agreement and three for a triangle. -/
namespace BitMatch.Scan
open TriangleFree Graph
variable {n m : ℕ} (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

theorem coherent_spec : coherent (raw G M s) = checkCoherent s := by
  apply Bool.eq_iff_iff.mpr
  simp only [coherent, raw_s, all_cells, rep, imp_test, decide_eq_true_eq,
    Fin.val_inj, (starCode_inj m).eq_iff, checkCoherent, scanAll_iff]

def field (b : Bool) (a : Star m) : Small m := if b then a.2.1 else a.1

private theorem side_spec (b : Bool) (a : Star m) :
    side (b,starCode a) = smallCode (field b a) := by
  cases b <;> rfl

private theorem all_small (x : Small m) (f : ℕ → Bool) :
    (smallCode x).all f = true ↔ ∀ i ∈ x.val, f i.val = true := by
  simp [smallCode, ← imp_iff_not_or]

private theorem slackA (a : Star m) : (starCode a).2.2.1 = a.2.2.1 := rfl
private theorem slackB (a : Star m) : (starCode a).2.2.2.1 = a.2.2.2.1 := rfl

private theorem tight_spec (c : ℕ) (u v : Bool) :
    c + ((if u then 1 else 0) + (if v then 1 else 0)) = 2 ↔
      (c : ℚ) + (bit u + bit v) = 2 := by
  cases u <;> cases v <;> simp only [bit, Bool.false_eq_true, ite_true, ite_false] <;> norm_cast

theorem testSide_spec (b : Bool) :
    testSide (raw G M s,b) = G.checkSide s (field b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [testSide, localStar, agreeStar, freeStar, raw_s, raw_m, all_cells, rep,
    Bool.and_eq_true, side_spec, length_smallCode, decide_eq_true_eq, slackA, slackB, tight_spec,
    all_small, endsAt_spec, all_range, imp_test, no_test, raw_edges, Fin.val_inj,
    decide_eq_decide, mem_smallCode, triple_spec, checkSide, scanAll_iff, and_imp]

theorem base_spec : base (raw G M s) = (checkCoherent s && G.checkStar s) := by
  rw [base, coherent_spec, testSide_spec, testSide_spec]
  rfl

end BitMatch.Scan
