-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CountedOracle
public import TriangleFree.CountedScan
public import TriangleFree.DigitsCode

@[expose] public section

namespace TriangleFree
/-- A false tag reports infeasibility. A true tag is followed by
the self-delimiting code of the attained maximum. -/
def maxCode : Option ℚ → List Bool
  | none => [false]
  | some q => true :: encodeRat q

def readMaxCode : List Bool → Option (Option ℚ × List Bool)
  | [] => none
  | false :: s => some (none,s)
  | true :: s => (decodeRat s).map (fun p => (some p.1,p.2))

theorem readMaxCode_append (x : Option ℚ) (s : List Bool) :
    readMaxCode (maxCode x ++ s) = some (x,s) := by
  cases x <;> simp [maxCode,readMaxCode,decodeRat_append]

theorem maxCode_append_inj {x y : Option ℚ} {u v : List Bool}
    (h : maxCode x ++ u = maxCode y ++ v) : x = y ∧ u = v := by
  simpa only [readMaxCode_append,Option.some.injEq,Prod.mk.injEq] using congrArg readMaxCode h

namespace Graph
variable {n m d r : ℕ} (G : Graph n m)

/-- The query type is supplied by the caller. A face-feasibility
response uses a single bit. -/
def replyCode (L : Word m → Lift m d r) (o : Oracle) (w : Vec m) :
    Counted.Call m → List Bool
  | .sectionLP M => maxCode (o.max (G.normalLP M (L M) w))
  | .faceLP M v Z => [o.check (G.faceLP M (L M) w v Z)]

end Graph
end TriangleFree
