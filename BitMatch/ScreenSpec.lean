-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.Screen
public import BitMatch.ScreenStarSpec
public import BitMatch.ScreenGroupSpec
public import BitMatch.ScreenShortSpec
public import TriangleFree.SurveyScreen

@[expose] public section

/-! The executable test agrees with the graph predicate for every
incumbent and transcript, without a size restriction. -/
namespace BitMatch
open TriangleFree Graph Scan
variable {n m : ℕ} (k : ℕ) (G : Graph n m) (M : Word m) (s : Finset (Fin n × Star m))

theorem screen_spec_unbounded :
    screen k (raw G M s) = G.accept M s := by
  rw [screen, base_spec, signed_spec, tipsOK_spec, groups_spec, accept]

theorem screen_spec_all (_hs : s.card ≤ k) :
    screen k (raw G M s) = G.accept M s :=
  screen_spec_unbounded k G M s

theorem screen_spec (_hm : G.Feasible M) (hs : s.card ≤ k) :
    screen k (n, List.ofFn fun i => ((G.edge i).1.val, (G.edge i).2.val),
      List.ofFn M, cellCode s) = G.accept M s :=
  screen_spec_all k G M s hs

end BitMatch
