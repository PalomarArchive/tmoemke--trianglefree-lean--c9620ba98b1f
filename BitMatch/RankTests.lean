-- SPDX-License-Identifier: Apache-2.0
module

public import BitMatch.RankTime
meta import BitMatch.RankTime

/-! Small exact tests for the separator, including its binary interface. -/
namespace BitMatch.Rank.Regression
open Turing.MultiTapeTM RationalLP.Strict

-- On the unit square the maximum of 2a - 6b is 2. Equality is not a cut.
#guard toRow [1/2,-1/3] [true,false] == [-3,-2]
#guard judge [1/2,-1/3] [2,-6] [true,false] == (true,[2,2,-6])
#guard judge [1/2,1/3] [2,-6] [true,false] == (false,[-3,2])
#guard judge [1,0] [2,-6] [true,false] == (false,[0,0])
-- Both maximizers at prices (1,0) give the same cut.
#guard judge [3/2,1/2] [1,0] [true,false] == (true,[1,1,0])
#guard judge [3/2,1/2] [1,0] [true,true] == (true,[1,1,0])
#guard normalized 1 [-1,3] == [-6,16]
#guard normalized 1 [0,0] == [0,0]

-- Exact optimization over {0,1}, breaking ties in favor of 0.
private def interval (x : ℚ) : Query := fun p => judge [x] p [decide (0 < p.headD 0)]

-- Run only a short prefix. A cut freezes the state, while an interior
-- point causes two consecutive updates with opposite signs.
private def first := iterateState (interval (3/2)) 1 2 1
#guard first == ([[32512]],[16])
#guard interval (3/2) (priceVec first) == (true,[520192,520192])
#guard update (interval (3/2)) 1 2 first == first
#guard (iterateState (interval (1/2)) 1 2 2).2 == [0]

-- A single isolated vertex has one matching and no factor. With zero
-- edges there are no iterations and the empty-family cut has only its RHS.
private def isolated (raw : List Bool) := if raw.headD false then [false] else []
#guard separateWith isolated (false :: Raw.pack (1,[],[])) == []
#guard separateWith isolated (true :: Raw.pack (1,[],[])) == encList encIntBin [-1]
#guard emptyCut [7,-3] == (true,[-1,0,0])

end BitMatch.Rank.Regression
