-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CertSwapEq
public import TriangleFree.CertDecodeTest
public import TriangleFree.CertChronicle
public import TriangleFree.CertStep

@[expose] public section

/-!
Use arbitrary witnesses of the reference parity to issue static
certificates. Input and output prices can be chosen first, and the
new cut has a prescribed domain and prescribed stored score.
-/
namespace TriangleFree.Search
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X : Cut W D K} {T : X.L.Round k} {L : Fin n → List (ParitySite m)}
    {H : List (Row n m)} {U : Assignment n m} {q : Port n m → ℝ}

theorem Layout.Round.SameVisit.zero_pair {M N : Layout (Port n m)}
    {S : M.Round k} {R : N.Round k} {A : Assignment n m} {V : Domain n m}
    {G : Table n m ℝ} (h : S.SameVisit R) (z : S.ZeroPair A V G) : R.ZeroPair A V G := by
  intro v
  rw [← h.sites,← h.proj]
  exact z v

namespace Cut

theorem Chronicle.make_pair (hist : P.Chronicle X L H)
    (pos : 0 < k) (gate : T.AtGates) (last : T.Last X.bits) (across : T.Across X.bits)
    (base : accepts X.S U) (pairs : T.ZeroPair X.A X.S (shift X.G (X.p-q)))
    (prices : T.Retains pos X.p q) (r) (hr : r ∈ T.fresh) :
    ∃ B : Stored W D K (T.next pos) (T.dom X.A X.S)
      (T.frozenScore X.A X.S X.G X.p q) (insert (T.newRow X.B X.A X.c) X.H),
      X.Step T ⟨_,_,_,_,B,q,T.project X.A X.A,X.c,⟨prices.next⟩⟩ r := by
  have allow : X.Allowed T q := ⟨gate,last,across,
    T.certified_of_zeroPair gate (c := X.c) across base pairs⟩
  obtain ⟨B,sites,labels,raw,keep⟩ :=
    X.B.contract_certified T pos allow.gate allow.across allow.last allow.certified prices
  let Y : Cut W D K := ⟨_,_,_,_,B,q,T.project X.A X.A,X.c,⟨prices.next⟩⟩
  exact ⟨B,⟨pos,allow,rfl,sites,labels,rfl,fun _ _ _ => rfl,prices,rfl,
    T.fresh_new X.B.frame X.bits pos allow.gate allow.across allow.last,
    (keep X.payment Y.payment).1,raw,T.count_lt pos,hr,
    hist.projection.gates.test hist.projection.bare T⟩⟩

end Cut
end TriangleFree.Search
