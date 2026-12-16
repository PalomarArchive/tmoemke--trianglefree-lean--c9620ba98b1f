-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertFinishSwap
public import TriangleFree.CertAtPair
public import TriangleFree.CertPairSwap
public import TriangleFree.CertHeightTies
public import TriangleFree.CertPost

@[expose] public section

/-!
Translate the exchange witnesses for a whole height block to the two
new adjacent cuts. The earlier projections in the block already have
a certificate. Their combined fiber maximum identifies the table just
before the two visits. Only the linear prices at their children matter.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual Position

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P F : Position W D K} {O X Y Z : Cut W D K} {T : X.L.Round k} {S : Y.L.Round j}
    {r s : Port n m} {u p q : Port n m → ℝ} {A : Assignment n m} {c : Port n m → Bool}
    {act : Light Y.L Y.S Y.G u A c} {L B C M : Fin n → List (ParitySite m)}
    {U R V : List (Row n m)} {H : ℝ}

theorem Chronicle.contact (h : P.cut.Chronicle O L U)
    (pre : O.Pull X B R p (X.before T Y ((Y.refresh act).before S Z q)))
    (pos : X.Positive) (first : X.Step T Y r)
    (live : (Y.refresh act).Positive) (next : (Y.refresh act).Step S Z s)
    (tail : Z.Fragment F.cut M V)
    (old : ∀ a ∈ R, F.rowHeight a = H)
    (a : F.rowHeight (T.newRow X.B X.A X.c) = H)
    (b : F.rowHeight (S.newRow Y.B A c) = H)
    (zero : ∀ G N : Fin n → List (ParitySite m),
      (∀ v, (B v ++ T.sites X.A v ++ S.sites A v ++ C v).Perm (G v ++ N v)) →
        ZeroAfter N O.S (shift O.G p) G) :
    P.ByOrder F (forestAt (fun v => L v ++ B v ++ T.sites X.A v ++ S.sites A v ++ M v))
      (U ++ R ++ S.newRow Y.B A c :: T.newRow X.B X.A X.c :: V) := by
  have move : Y.Fragment (Y.refresh act) (fun _ => []) [] := .move .start act
  obtain ⟨stay,apart⟩ := first.tied_independent move live next tail.gates a (by simp) b
  have steps := Fragment.push (.move (.push pre.fragment pos first) act) live next
  have same : ∀ t ∈ R ++ [T.newRow X.B X.A X.c] ++ [S.newRow Y.B A c],
      F.rowHeight t = H := by
    intro t ht
    simp only [List.mem_append,List.mem_singleton] at ht
    rcases ht with (ht | rfl) | rfl
    · exact old _ ht
    · exact a
    exact b
  have pair := (steps.tied_sites tail.gates same).1
  obtain ⟨atT,atS⟩ := first.at_pair next stay apart pair q
  have rest : X.Fragment F.cut
      (fun v => [] ++ T.sites X.A v ++ S.sites A v ++ M v)
      ([] ++ [T.newRow X.B X.A X.c] ++ [S.newRow Y.B A c] ++ V) :=
    (Fragment.push (.move (.push .start pos first) act) live next).append tail
  have retained := pre.fragment.tied_rows rest.gates old
  obtain ⟨dom,fiber⟩ := pre.fragment.post (pre.raw retained)
  have st (v) : (B v ++ T.sites X.A v ++ S.sites A v ++ C v).Perm
      (B v ++ (S.sites A v ++ T.sites X.A v ++ C v)) := by
    simp only [List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _
  have sPairs : ZeroAfter (S.sites A) O.S (shift O.G p) B := by
    intro v t ht
    exact zero B (fun w => S.sites A w ++ T.sites X.A w ++ C w) st v t
      (List.mem_append_left _ (List.mem_append_left _ ht))
  have tPairs : ZeroAfter (T.sites X.A) O.S (shift O.G p) (fun v => B v ++ S.sites A v) := by
    intro v t ht
    refine zero (fun w => B w ++ S.sites A w) (fun w => T.sites X.A w ++ C w) ?_ v t (List.mem_append_left _ ht)
    intro w
    simpa only [List.append_assoc] using st w
  obtain ⟨sOk,tOk⟩ := first.pair_swap next (first.clear_of_pair S stay apart)
    dom fiber atT atS sPairs tPairs
  exact (h.append pre.fragment).finish_swap pos live first next tail stay apart sOk tOk

end TriangleFree.Search.Cut
