-- SPDX-License-Identifier: Apache-2.0
module

public import RationalLP.RankTime

@[expose] public section

/-! Ordinary weak inequalities as a strict system in one extra variable.
Use the small-solution and small-certificate bounds for the primal and
dual systems respectively. The strict solver only needs their bit lengths. -/
namespace RationalLP
open Turing.MultiTapeTM

abbrev ISys := ℕ × List (List ℤ × ℤ)
abbrev iRowEnc := encProd (encList encIntBin) encIntBin
abbrev iSysEnc := encProd encUnary (encList iRowEnc)

namespace Inequality

def largest (rows : List (List ℤ)) : ℕ :=
  (rows.flatten.map Int.natAbs).foldl max 0

def weightBound (a : ISys) : ℕ := largest (a.2.map fun p => p.2 :: p.1)

def bound (r s B : ℕ) : ℕ := r^r * (s * (B+1)^2 + 1)^r

def cap (a : ISys) : ℕ := bound (2*a.1+a.2.length) a.2.length (weightBound a)

/-- Take C strictly larger than the total mass of a small certificate. -/
def factor (a : ISys) : ℕ :=
  a.2.length * bound a.2.length (a.1+1) (weightBound a) + 1

def tilt (c : ℤ) (r : List ℤ × ℤ) : List ℤ :=
  (c*r.2 + 1) :: r.1.map (fun v => 0 - c*v)

def compile (a : ISys) : List (List ℤ) :=
  (1 :: List.replicate a.1 0) :: a.2.map (tilt (factor a))

def width (a : ISys) : ℕ := ((largest (compile a) + 1) * cap a).size

def scan (rows : List (List ℤ)) (p : List ℤ) : Bool × List ℤ :=
  let bad := rows.filter fun r => !(decide (0 < Strict.dotRow r p))
  if decide (bad.length = 0) then (true,[1]) else (false,bad.headD [])

end Inequality

def idecide (a : ISys) : Bool :=
  decide ((Strict.search (Inequality.scan (Inequality.compile a)) (a.1+1)
    (Inequality.width a)).length = 1)

end RationalLP
