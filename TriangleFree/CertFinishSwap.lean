-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapForest
public import TriangleFree.CertByOrder
public import TriangleFree.CertSplit
public import TriangleFree.CertPairFiber

@[expose] public section

/-!
Replay a swapped pair in the original context. The exact terminal
position and its decoding forest are preserved.
-/
namespace TriangleFree.Search.Cut
open TriangleFree.Dual Layout.Round Position

variable {n m k j : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P Z : Position W D K} {X Y Q : Cut W D K} {T : X.L.Round k} {S : Y.L.Round j}
    {r s : Port n m} {u : Port n m → ℝ} {B : Assignment n m} {c : Port n m → Bool}
    {act : Light Y.L Y.S Y.G u B c} {J M : Fin n → List (ParitySite m)}
    {R H : List (Row n m)}

theorem Step.clear_of_pair (first : X.Step T Y r) (S : Y.L.Round j)
    (stay : T.fresh ∈ S.untouched) (apart : ∀ a, ¬S.away a → T.away a) :
    ∀ a, T.Clear a ∨ S.Clear a :=
  T.clear_either S first.pos first.layout stay apart

theorem Chronicle.finish_swap (hpre : P.cut.Chronicle X J R)
    (pos : X.Positive) (live : (Y.refresh act).Positive)
    (first : X.Step T Y r) (next : (Y.refresh act).Step S Q s)
    (tail : Q.Fragment Z.cut M H)
    (stay : T.fresh ∈ S.untouched) (apart : ∀ a, ¬S.away a → T.away a)
    (pairS : S.ZeroPair B X.S (shift X.G (u-Q.p)))
    (pairT : T.ZeroPair X.A (S.dom B X.S)
      (shift (S.score B X.S (shift X.G (u-Q.p))) (X.p-Y.p))) :
    P.ByOrder Z (forestAt (fun v => J v ++ T.sites X.A v ++ S.sites B v ++ M v))
      (R ++ S.newRow Y.B B c :: T.newRow X.B X.A X.c :: H) := by
  obtain ⟨_,base⟩ := X.accepts_of_position Z
  have replay := hpre.swap_zero first next pos live stay apart base pairS pairT
  refine ⟨_,?_,(first.swap_forest S stay apart B J M).symm⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using replay.append tail

end TriangleFree.Search.Cut
