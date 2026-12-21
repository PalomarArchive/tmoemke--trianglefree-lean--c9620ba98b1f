-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.ScreenGroup
public import BitMatch.ScreenShort

@[expose] public section

/-! A multitape program for the bounded transcript test. Edge and vertex
indices are unary. Every constituent runs in polynomial time for each fixed
budget, including on malformed inputs. The graph-level specification is in
`BitMatch.ScreenSpec`. -/
namespace BitMatch
open Turing.MultiTapeTM Scan

def screen (_k : ℕ) (d : Input) : Bool :=
  base d && signed d && tipsOK d && groups d

theorem screen_time (k : ℕ) : ComputableInPolyTime (screen k)
    (encProd encUnary (encProd (encList (encProd encUnary encUnary))
      (encProd (encList encBool) cellDataEnc))) encBool := by
  change Timed (screen k)
  unfold screen
  sc_time base_time signed_time tipsOK_time groups_time

end BitMatch
