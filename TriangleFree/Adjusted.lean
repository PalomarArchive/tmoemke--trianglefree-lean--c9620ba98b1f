-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Roots
public import TriangleFree.FirstPrice
public import TriangleFree.FirstGeneric

@[expose] public section

namespace TriangleFree.Search.FirstCycle
open TriangleFree.Dual

variable {n m : ℕ} {S : Domain n m} {G : Table n m ℝ} {D : Finset (Port n m)}
    {W : Wires n m} (B : FirstCycle W S G D)

noncomputable def adjusted (σ : Port n m → ℝ) (fee : ℝ) : Table n m ℝ :=
  fun v => adjust (B.score v) (B.C.firstPrice σ fee v)

theorem adjusted_exchange (σ : Port n m → ℝ) (fee : ℝ) (v) :
    Exchange (B.dom v) (B.adjusted σ fee v) :=
  exchange_adjust (B.exchange _) _

theorem last_disagreement : FirstCut.LastDisagreement B.C B.word := B.last

theorem certified : (FirstCut.step B.C S G B.word).cut.Certified :=
  FirstCut.certified B.C S G B.word B.start.peak B.turns

end TriangleFree.Search.FirstCycle
