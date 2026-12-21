-- SPDX-License-Identifier: Apache-2.0
module
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Bits
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Size
@[expose] public section

/-! # Exact incumbent cones for triangle-free 2-matchings
The vertices and edges are numbered. Every edge has its smaller endpoint
first, and the edge table is injective. A Boolean word selects an edge
subset. There is no degree bound on the input graph.
-/
namespace TriangleFreePublication
abbrev Word (m : ℕ) := Fin m → Bool
abbrev Vec (m : ℕ) := Fin m → ℚ
def bit (b : Bool) : ℚ := if b then 1 else 0
def dot {m : ℕ} (a y : Vec m) : ℚ := ∑ i, a i * y i
def value {m : ℕ} (a : Vec m) (x : Word m) : ℚ := ∑ i, a i * bit (x i)
variable {n m : ℕ} (edge : Fin m → Fin n × Fin n)
def incidence (v : Fin n) : Vec m :=
  fun i => if (edge i).1 = v ∨ (edge i).2 = v then 1 else 0
def degree (x : Word m) (v : Fin n) : ℚ := value (incidence edge v) x
def triangle (i j k : Fin m) : Prop :=
  (edge i).1 = (edge j).1 ∧ (edge i).2 = (edge k).1 ∧
  (edge j).2 = (edge k).2
def feasible (x : Word m) : Prop :=
  (∀ v, degree edge x v ≤ 2) ∧
  ∀ i j k, triangle edge i j k → x i = true → x j = true → x k = false
noncomputable def family : Finset (Word m) := by
  classical
  exact Finset.univ.filter (feasible edge)
/-- Every nonnegative rational combination of differences from M. -/
def directionCone (M : Word m) (y : Vec m) : Prop :=
  ∃ t : Word m → ℚ,
    (∀ X ∈ family edge, 0 ≤ t X) ∧
    y = fun i => ∑ X ∈ family edge, t X * (bit (X i) - bit (M i))
/-- Elementary inequalities tight at the incumbent. -/
def localRows (M : Word m) (y : Vec m) : Prop :=
  (∀ i, M i = false → 0 ≤ y i) ∧
  (∀ v, degree edge M v = 2 → dot (incidence edge v) y ≤ 0)
def smallEntry (k : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, (z : ℚ) = x ∧ |z| ≤ k
/--
For every feasible incumbent of every finite simple graph, and each
integer k at least 462, its rational feasible-direction cone is exactly
the projection of a homogeneous rational linear system with the displayed
polynomial bounds on auxiliary variable and row counts. The additional
elementary rows number at most m+n. The lift coefficients are bounded
integers. For fixed k the bounds are polynomial in graph size.
The machine theorems below cover both optimization problems and
strong separation of their convex hulls.
-/
theorem exact_bounded_incumbent_cone
    (ordered : ∀ i, (edge i).1 < (edge i).2)
    (simple : Function.Injective edge)
    (M : Word m) (hm : feasible edge M) (k : ℕ) (hk : 462 ≤ k) :
    ∃ (d r : ℕ) (A : Fin r → Vec m) (B : Fin r → Vec d),
      d ≤ 26244^k * (n+m+1)^(5*k) ∧
      r ≤ (4*26244^k) * (n+m+1)^(5*k+1) ∧
      (∀ i j, smallEntry k (A i j)) ∧
      (∀ i j, smallEntry k (B i j)) ∧
      ∀ y : Vec m,
        (localRows edge M y ∧
          ∃ z : Vec d, ∀ i, dot (A i) y + dot (B i) z ≤ 0) ↔
        directionCone edge M y := by
  sorry

/-! ## The cone in real edge space -/
abbrev RealVec (m : ℕ) := Fin m → ℝ
noncomputable def realDot (a : Vec m) (y : RealVec m) : ℝ :=
  ∑ i, (a i : ℝ) * y i
/-- All nonnegative real combinations of feasible edge differences. -/
def realDirectionCone (M : Word m) (y : RealVec m) : Prop :=
  ∃ t : Word m → ℝ, (∀ X ∈ family edge, 0 ≤ t X) ∧
    y = fun i => ∑ X ∈ family edge, t X * ((bit (X i) : ℝ) - (bit (M i) : ℝ))
/-- The same integer rows, with real edge and auxiliary variables. -/
def realProjection (M : Word m) {d r : ℕ} (A : Fin r → Vec m) (B : Fin r → Vec d)
    (y : RealVec m) : Prop :=
  (∀ i, M i = false → 0 ≤ y i) ∧
  (∀ v, degree edge M v = 2 → realDot (incidence edge v) y ≤ 0) ∧
  ∃ z : RealVec d, ∀ i, realDot (A i) y + realDot (B i) z ≤ 0
/-- The same bounded integer matrix describes the rational and real
cones, with no change to the row or column bounds. -/
theorem exact_real_incumbent_cone
    (ordered : ∀ i, (edge i).1 < (edge i).2)
    (simple : Function.Injective edge)
    (M : Word m) (hm : feasible edge M) (k : ℕ) (hk : 462 ≤ k) :
    ∃ (d r : ℕ) (A : Fin r → Vec m) (B : Fin r → Vec d),
      d ≤ 26244^k * (n+m+1)^(5*k) ∧
      r ≤ (4*26244^k) * (n+m+1)^(5*k+1) ∧
      (∀ i j, smallEntry k (A i j)) ∧
      (∀ i j, smallEntry k (B i j)) ∧
      (∀ y : Vec m,
        (localRows edge M y ∧
          ∃ z : Vec d, ∀ i, dot (A i) y + dot (B i) z ≤ 0) ↔
        directionCone edge M y) ∧
      ∀ y : RealVec m, realProjection edge M A B y ↔ realDirectionCone edge M y := by
  sorry
/-- The selected word saturates every vertex as well as being feasible. -/
def factorFeasible (x : Word m) : Prop :=
  feasible edge x ∧ ∀ v, degree edge x v = 2
/-- An exact LP service receives and returns finite bit strings. -/
abbrev Service := List Bool → List Bool
def encodeDigits : ℕ → ℕ → List Bool
  | 0, _ => [false]
  | k+1, n => true :: decide (n % 2 = 1) :: encodeDigits k (n / 2)
def encodeNat (n : ℕ) := encodeDigits (n.log2+1) n
def encodeRat (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (encodeNat q.num.natAbs ++ encodeNat q.den)
def dimension (n : ℕ) : List Bool := List.replicate n true ++ [false]
def block {α : Type} {q : ℕ} (write : α → List Bool) (x : Fin q → α) : List Bool :=
  (List.ofFn x).flatMap write
def encodeLP {p r : ℕ} (row : Fin r → Vec p) (rhs : Vec r) (obj : Vec p) :
    List Bool :=
  dimension p ++ dimension r ++ block (block encodeRat) row ++
    block encodeRat rhs ++ block encodeRat obj
def maxCode : Option ℚ → List Bool
  | none => [false]
  | some q => true :: encodeRat q
def lpHolds {p r : ℕ} (row : Fin r → Vec p) (rhs : Vec r) (y : Vec p) :
    Prop := ∀ i, dot (row i) y ≤ rhs i
def lpFeasible {p r : ℕ} (row : Fin r → Vec p) (rhs : Vec r) : Prop :=
  ∃ y, lpHolds row rhs y
def lpAnswer {p r : ℕ} (row : Fin r → Vec p) (rhs : Vec r) (obj : Vec p) :
    Option ℚ → Prop
  | none => ¬ lpFeasible row rhs
  | some v => (∀ y, lpHolds row rhs y → dot obj y ≤ v) ∧
      ∃ y, lpHolds row rhs y ∧ dot obj y = v
/-- Exact rational feasibility and attained-optimum queries. Unbounded
maximization queries are unspecified; infeasibility has a distinct code. -/
def exactService (s : Service) : Prop :=
  (∀ (p r : ℕ) (row : Fin r → Vec p) (rhs : Vec r) (obj : Vec p),
    (∃ v, lpAnswer row rhs obj v) →
    ∃ v, lpAnswer row rhs obj v ∧ s (false :: encodeLP row rhs obj) = maxCode v) ∧
  (∀ (p r : ℕ) (row : Fin r → Vec p) (rhs : Vec r) (obj : Vec p),
    ∃ b : Bool, (b = true ↔ lpFeasible row rhs) ∧
      s (true :: encodeLP row rhs obj) = [b])
/-- One sign bit per edge plus the binary lengths of the absolute
numerators and denominators, counting one digit for zero. -/
def weightBits (w : Vec m) : ℕ :=
  m + (∑ i, ((w i).num.natAbs.log2 + 1)) + ∑ i, ((w i).den.log2 + 1)
def traceBounds (n : ℕ) (s : Service) (w : Vec m)
    (requests : List (List Bool)) : Prop :=
  requests.length ≤ 4 * (m+1) * m^2 * (m.log2+1) ∧
  (requests.flatMap id).length ≤
    4 * (36*(11+(462 : ℕ).log2)*26244^(2*462) * (n+m+weightBits w+1)^(10*462+6)) ∧
  (requests.flatMap s).length ≤ 40 * (n+m+weightBits w+1)^4

/-! The driver is fixed independently of its lift matrices. Its only
responses from the service come through the two encoded LP query forms.
The interpreter, not the driver, constructs the request transcript. -/
namespace Driver
abbrev Bits := List Bool
variable {n m d r : ℕ} (edge : Fin m → Fin n × Fin n)
variable (A : Word m → Fin r → Vec m) (B : Word m → Fin r → Vec d)
variable (w : Vec m)
def lower (e : Fin m) : Vec m := fun i => if i = e then -1 else 0
def sign (M : Word m) : Vec m := fun i => if M i then -1 else 1
def elementary (M : Word m) : Fin m ⊕ Fin n → Vec m
  | .inl i => if M i = false then lower i else 0
  | .inr v => if degree edge M v = 2 then incidence edge v else 0
abbrev Rows (p r : ℕ) := Fin r → Vec p × ℚ
def equality {p : ℕ} (a : Vec p) (b : ℚ) : Rows p 2 :=
  Fin.append (fun _ : Fin 1 => (a,b)) (fun _ : Fin 1 => (-a,-b))
def zeros {p t : ℕ} (a : Fin t → Vec p) : Rows p (2*t) :=
  Fin.append (fun i => (a i, (0 : ℚ))) (fun i => (-a i, (0 : ℚ))) ∘ Fin.cast (two_mul t)
def coneRows (M : Word m) : Rows (m+d) (r+(m+n)) :=
  Fin.append (fun i => (Fin.append (A M i) (B M i), 0))
    (fun j => (Fin.append (elementary edge M (Fin.append Sum.inl Sum.inr j)) (0 : Vec d), 0))
def normalRows (M : Word m) : Rows (m+d) (r+(m+n)+2) :=
  Fin.append (coneRows edge A B M) (equality (Fin.append (sign M) (0 : Vec d)) 1)
def zeroRow (d : ℕ) (Z : Finset (Fin m)) (i : Fin m) : Vec (m+d) :=
  Fin.append (if i ∈ Z then lower i else (0 : Vec m)) (0 : Vec d)
def encodeRows {p t : ℕ} (R : Rows p t) (obj : Vec p) : Bits :=
  encodeLP (fun i => (R i).1) (fun i => (R i).2) obj
/-- Maximize the improvement on the normalized cone section. -/
def sectionCode (M : Word m) : Bits :=
  false :: encodeRows (normalRows edge A B M) (Fin.append w (0 : Vec d))
/-- Keep the normalized optimum fixed and test coordinate zeros. -/
def faceCode (M : Word m) (v : ℚ) (Z : Finset (Fin m)) : Bits :=
  true :: encodeRows (Fin.append (normalRows edge A B M)
    (Fin.append (equality (Fin.append w (0 : Vec d)) v) (zeros (zeroRow d Z)))) 0
def decodeNat : Bits → Option (ℕ × Bits)
  | false :: s => some (0,s)
  | true :: b :: s => (decodeNat s).map fun p => (2 * p.1 + b.toNat,p.2)
  | _ => none
def decodeRat : Bits → Option (ℚ × Bits)
  | [] => none
  | neg :: s => do
    let (a,t) ← decodeNat s
    let (d,u) ← decodeNat t
    if d = 0 then none
    else some ((((if neg then -(a : ℤ) else (a : ℤ)) : ℤ) : ℚ) / d, u)
def readMaxCode : Bits → Option (Option ℚ × Bits)
  | [] => none
  | false :: s => some (none,s)
  | true :: s => (decodeRat s).map (fun p => (some p.1,p.2))
def parse (b : Bits) : Option ℚ :=
  match readMaxCode b with
  | some (v,[]) => v
  | _ => none
inductive Protocol (α : Type) where
  | done (a : α)
  | ask (q : Bits) (next : Bits → Protocol α)
variable {α : Type}
def run (s : Service) : Protocol α → List Bits → α × List Bits
  | .done a, log => (a, log)
  | .ask q next, log => run s (next (s q)) (q :: log)
def execute (p : Protocol α) (s : Service) : α × List Bits :=
  let r := run s p []
  (r.1, r.2.reverse)
def flipOutside (M : Word m) (Z : Finset (Fin m)) : Word m :=
  fun i => if i ∈ Z then M i else !(M i)
def emptyWord : Word m := fun _ => false
def rounds (m : ℕ) := min (2 * m) (4 * (m.log2 + 1)) * m * m
/-- Try each coordinate in order, even when feasibility is refused. -/
def sweep (M : Word m) (v : ℚ) (finish : Finset (Fin m) → Protocol α) :
    List (Fin m) → Finset (Fin m) → Protocol α
  | [], Z => finish Z
  | i :: is, Z =>
    let trial := insert i Z
    .ask (faceCode edge A B w M v trial) fun b =>
      sweep M v finish is (if b == [true] then trial else Z)
def step (x : Vector Bool m) (finish : Vector Bool m → Protocol α) : Protocol α :=
  let M := x.get
  .ask (sectionCode edge A B w M) fun b =>
    match parse b with
    | none => finish (Vector.ofFn M)
    | some v =>
      if 0 < v then
        sweep edge A B w M v (fun Z => finish (Vector.ofFn (flipOutside M Z)))
          (List.finRange m) ∅
      else finish (Vector.ofFn M)
def loop (finish : Vector Bool m → Protocol α) : ℕ → Vector Bool m → Protocol α
  | 0, x => finish x
  | k+1, x => step edge A B w x fun y =>
      if y = x then finish x else loop finish k y
def solve (finish : Word m → α) : Protocol α :=
  loop edge A B w (fun x => .done (finish x.get)) (rounds m) (Vector.ofFn emptyWord)
def matching : Protocol (Word m) := solve edge A B w id
def factorWeights : Vec m :=
  fun i => w i + (1 + ∑ j, |w j|) * ∑ v, incidence edge v i
def factor : Protocol (Option (Word m)) :=
  solve edge A B (factorWeights edge w)
    fun X => if ∀ v, degree edge X v = 2 then some X else none
end Driver
/--
There is one bounded-size lift builder independent of weights and LP replies.
It gives the exact cone at every feasible incumbent. With this very builder,
the two explicitly specified LP-query programs, interpreted only against the
binary LP service, return optimal matchings and factors (or detect factor
infeasibility) with polynomially bounded actual requests and responses.
The machine theorem below accounts for a separate implementation
using only feasibility queries.
-/
theorem exact_optimization_with_lp_programs
    (ordered : ∀ i, (edge i).1 < (edge i).2)
    (simple : Function.Injective edge) :
    ∃ (d r : ℕ) (A : Word m → Fin r → Vec m) (B : Word m → Fin r → Vec d),
      d ≤ 26244^462 * (n+m+1)^(5*462) ∧
      r ≤ (4*26244^462) * (n+m+1)^(5*462+1) ∧
      (∀ M i j, smallEntry 462 (A M i j)) ∧
      (∀ M i j, smallEntry 462 (B M i j)) ∧
      (∀ M, feasible edge M → ∀ y : Vec m,
        (localRows edge M y ∧
          ∃ z : Vec d, ∀ i, dot (A M i) y + dot (B M i) z ≤ 0) ↔
        directionCone edge M y) ∧
      ∀ (s : Service) (w : Vec m), exactService s →
      let X := Driver.execute (Driver.matching edge A B w) s
      let F := Driver.execute (Driver.factor edge A B w) s
      (feasible edge X.1 ∧ (∀ Y, feasible edge Y → value w Y ≤ value w X.1) ∧
        traceBounds n s w X.2) ∧
      ((F.1 = none ↔ ¬ ∃ Y, factorFeasible edge Y) ∧
        (∀ Y, F.1 = some Y → factorFeasible edge Y ∧
          ∀ Z, factorFeasible edge Z → value w Z ≤ value w Y) ∧
        traceBounds n s w F.2) := by
  sorry

/-! ## Polynomial time and space on a deterministic Turing machine
The input format is independent of the LP request and reply formats.
A frame prefixes each data bit by 1. A final 0 ends the frame.
The left component of a pair and every element of a list are framed.
-/
namespace MachineInput
def frame (bs : List Bool) : List Bool :=
  bs.flatMap (fun b => [true,b]) ++ [false]
def unary (u : ℕ) : List Bool := List.replicate u true
def endpoints (uv : ℕ × ℕ) : List Bool := frame (unary uv.1) ++ unary uv.2
/-- The reduced numerator has a sign bit, set for a negative value.
Both magnitudes are binary, least significant bit first. Zero has an
empty magnitude in the code and costs one digit in `weightBits`. -/
def price (q : ℚ) : List Bool :=
  frame (decide (q.num < 0) :: q.num.natAbs.bits) ++ q.den.bits
/-- A vertex count followed by two lists in edge order. The first
contains pairs of vertex labels and the second contains the prices. -/
def graph (w : Vec m) : List Bool :=
  let edges := List.ofFn fun i => ((edge i).1.val,(edge i).2.val)
  frame (unary n) ++
    (frame (edges.flatMap (fun uv => frame (endpoints uv))) ++
      (List.ofFn w).flatMap (fun q => frame (price q)))
end MachineInput
/-- One finite machine and common polynomial bounds for both problems.
The first bit selects the task. For a matching, the answer consists of
the m incidence bits. For a factor, the initial output bit indicates
success. A single zero bit reports infeasibility.
The first time and space bound applies to all strings, even malformed
ones. On graph inputs the same machine also satisfies a bound in the
numbers of vertices and edges and the total signed binary price length.
Each run starts and ends with blank work tapes. -/
theorem exact_optimization_on_turing_machine :
    ∃ (f : List Bool → List Bool) (k C D : ℕ) (Q : Type) (_ : Finite Q)
      (tm : Turing.MultiTapeTM k Bool Q),
      (∀ bits : List Bool, tm.ComputesTidilyInTimeAndSpace bits (f bits)
        (C * (bits.length + 1)^D) (C * (bits.length + 1)^D)) ∧
      ∀ {n m : ℕ} (edge : Fin m → Fin n × Fin n),
        (∀ i, (edge i).1 < (edge i).2) → Function.Injective edge →
        ∀ w : Vec m,
          let data := MachineInput.graph edge w
          let size := n + m + weightBits w
          (∀ mode : Bool,
            let bits := mode :: data
            2 * size + 3 ≤ bits.length ∧ bits.length ≤ 3 * (size + 1)^2 ∧
            tm.ComputesTidilyInTimeAndSpace bits (f bits)
              (C * (size + 1)^D) (C * (size + 1)^D)) ∧
          (∃ X, f (false :: data) = List.ofFn X ∧ feasible edge X ∧
            ∀ Y, feasible edge Y → value w Y ≤ value w X) ∧
          ((∃ X, f (true :: data) = true :: List.ofFn X ∧ factorFeasible edge X ∧
            ∀ Y, factorFeasible edge Y → value w Y ≤ value w X) ∨
           (f (true :: data) = [false] ∧ ¬ ∃ X, factorFeasible edge X)) := by
  sorry
noncomputable def realValue {m : ℕ} (w : Fin m → ℝ) (X : Word m) :=
  ∑ i, w i * (bit (X i) : ℝ)
/-- An integral representation preserves the weak order of all edge sets,
with a uniform bound independent of the magnitudes of the real prices. -/
theorem short_integral_prices {m : ℕ} (w : Fin m → ℝ) :
    ∃ p : Fin m → ℤ, (∀ i, |p i| ≤ ((m+1).factorial : ℤ)) ∧
      ∀ X Y, value (fun i => (p i : ℚ)) X ≤ value (fun i => (p i : ℚ)) Y ↔
        realValue w X ≤ realValue w Y := by
  sorry
/-- Every real price vector admits a rational representation preserving all
comparisons between subsets. The machine is run on this representation.
No computation on a real number is assumed or asserted. -/
theorem exact_optimization_with_real_prices :
    ∃ (f : List Bool → List Bool) (k C D : ℕ) (Q : Type) (_ : Finite Q)
      (tm : Turing.MultiTapeTM k Bool Q),
      (∀ bits : List Bool, tm.ComputesTidilyInTimeAndSpace bits (f bits)
        (C * (bits.length + 1)^D) (C * (bits.length + 1)^D)) ∧
      ∀ {m : ℕ} (w : Fin m → ℝ), ∃ q : Vec m,
       (∀ X Y, value q X ≤ value q Y ↔ realValue w X ≤ realValue w Y) ∧
       ∀ {n : ℕ} (edge : Fin m → Fin n × Fin n),
        (∀ i, (edge i).1 < (edge i).2) → Function.Injective edge →
          let data := MachineInput.graph edge q
          let size := n + m + weightBits q
          (∀ mode : Bool,
            let bits := mode :: data
            2 * size + 3 ≤ bits.length ∧ bits.length ≤ 3 * (size + 1)^2 ∧
            tm.ComputesTidilyInTimeAndSpace bits (f bits)
              (C * (size + 1)^D) (C * (size + 1)^D)) ∧
          (∃ X, f (false :: data) = List.ofFn X ∧ feasible edge X ∧
            ∀ Y, feasible edge Y → realValue w Y ≤ realValue w X) ∧
          ((∃ X, f (true :: data) = true :: List.ofFn X ∧ factorFeasible edge X ∧
            ∀ Y, factorFeasible edge Y → realValue w Y ≤ realValue w X) ∨
           (f (true :: data) = [false] ∧ ¬ ∃ X, factorFeasible edge X)) := by
  sorry
/-- Real convex hull of the incidence vectors. The family of factors
may be empty. No dimension assumption is made. -/
noncomputable def polytope {m : ℕ} (F : Word m → Prop) : Set (Fin m → ℝ) :=
  convexHull ℝ (Set.range (fun X : Subtype F => fun i =>
    if X.val i then (1 : ℝ) else 0))
def MachineInput.cut {m : ℕ} (q : Fin m → ℤ) (b : ℤ) : List Bool :=
  (b :: List.ofFn q).flatMap fun z =>
    MachineInput.frame (decide (z < 0) :: z.natAbs.bits)
/-- One deterministic machine for both strong separation problems.
The selector is false for matchings and true for factors. An empty answer
certifies membership. Otherwise the machine gives b and the m integer
coefficients of a valid inequality violated strictly by the query point.
For an empty hull the contradictory inequality 0 ≤ -1 is valid. -/
theorem strong_separation_on_turing_machine :
    ∃ (f : List Bool → List Bool) (k C D : ℕ) (Q : Type) (_ : Finite Q)
      (tm : Turing.MultiTapeTM k Bool Q),
      (∀ bits : List Bool, tm.ComputesTidilyInTimeAndSpace bits (f bits)
        (C * (bits.length + 1)^D) (C * (bits.length + 1)^D)) ∧
      ∀ {n m : ℕ} (edge : Fin m → Fin n × Fin n),
        (∀ i, (edge i).1 < (edge i).2) → Function.Injective edge →
        ∀ (x : Vec m) (mode : Bool),
          let bits := mode :: MachineInput.graph edge x
          let size := n + m + weightBits x
          let P := polytope (if mode then factorFeasible edge else feasible edge)
          2 * size + 3 ≤ bits.length ∧ bits.length ≤ 3 * (size + 1)^2 ∧
          tm.ComputesTidilyInTimeAndSpace bits (f bits)
            (C * (size + 1)^D) (C * (size + 1)^D) ∧
          ((f bits = [] ∧ (fun i => (x i : ℝ)) ∈ P) ∨
            ∃ (q : Fin m → ℤ) (b : ℤ), f bits = MachineInput.cut q b ∧ f bits ≠ [] ∧
              (∀ z ∈ P, ∑ i, z i * (q i : ℝ) ≤ (b : ℝ)) ∧
              (b : ℝ) < ∑ i, (x i : ℝ) * (q i : ℝ)) := by
  sorry
end TriangleFreePublication

/-!
## Exact real optimization and metered controllers
The additional declarations specify the 13 extension targets for local comparison.
The three implementation choices are the bit algorithm, the mixed query protocol,
and its bounded array program. The statements fix the semantics of the programs,
the counts and the input and output formats. No project implementation is imported.
-/

namespace TriangleFree
abbrev Vec (m : ℕ) := Fin m → ℚ
variable {m : ℕ}
def weightBits (w : Vec m) : ℕ :=
  m + (∑ i, ((w i).num.natAbs.log2 + 1)) + ∑ i, ((w i).den.log2 + 1)
def commonDen (w : Vec m) : ℕ := ∏ i, (w i).den
def ratBits (q : ℚ) : ℕ :=
  1 + (q.num.natAbs.log2 + 1) + (q.den.log2 + 1)
end TriangleFree
/- Lean 4.37 compares the numeric unfolding hints on dependent definitions.
The following identity functions on types preserve the three implementation
depths when replacing the algorithms by holes. These aliases occur only inside
the three holes, never in the statements, their definitions or the solution. -/
namespace ChallengeHoleType
universe u
def depth1 (α : Type u) : Type u := α
def depth2 (α : Type u) : Type u := depth1 α
def depth3 (α : Type u) : Type u := depth2 α
def depth4 (α : Type u) : Type u := depth3 α
def depth5 (α : Type u) : Type u := depth4 α
def depth6 (α : Type u) : Type u := depth5 α
def depth7 (α : Type u) : Type u := depth6 α
def depth8 (α : Type u) : Type u := depth7 α
def depth9 (α : Type u) : Type u := depth8 α
def depth10 (α : Type u) : Type u := depth9 α
def depth11 (α : Type u) : Type u := depth10 α
def depth12 (α : Type u) : Type u := depth11 α
def depth13 (α : Type u) : Type u := depth12 α
def depth14 (α : Type u) : Type u := depth13 α
def depth15 (α : Type u) : Type u := depth14 α
def depth16 (α : Type u) : Type u := depth15 α
def depth17 (α : Type u) : Type u := depth16 α
def depth18 (α : Type u) : Type u := depth17 α
def depth19 (α : Type u) : Type u := depth18 α
def depth20 (α : Type u) : Type u := depth19 α
def depth21 (α : Type u) : Type u := depth20 α
def depth22 (α : Type u) : Type u := depth21 α
def depth23 (α : Type u) : Type u := depth22 α
def depth24 (α : Type u) : Type u := depth23 α
def depth25 (α : Type u) : Type u := depth24 α
def depth26 (α : Type u) : Type u := depth25 α
def depth27 (α : Type u) : Type u := depth26 α
def depth28 (α : Type u) : Type u := depth27 α
def depth29 (α : Type u) : Type u := depth28 α
end ChallengeHoleType

namespace BitMatch
def machine (k : ℕ) : List Bool → List Bool :=
  (by sorry : ChallengeHoleType.depth29 (List Bool → List Bool))
end BitMatch

namespace StrongFace
abbrev Z (m : ℕ) := Fin m → ℤ
abbrev R (m : ℕ) := Fin m → ℝ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℤ
variable {m : ℕ}
def val (w : R m) (x : Z m) : ℝ := ∑ i, w i * (x i : ℝ)
def supp {α : Type} [Zero α] (J : Finset (Fin m)) (p : Fin m → α) : Prop :=
  ∀ i, i ∉ J → p i = 0
def Binary (S : Set (Z m)) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ i, |(x-y) i| ≤ 1
def face (S : Set (Z m)) (p : Z m) : Set (Z m) :=
  {x | x ∈ S ∧ ∀ y ∈ S, p ⬝ᵥ y ≤ p ⬝ᵥ x}
def opt (S : Set (Z m)) (w : R m) : Set (Z m) :=
  {x | x ∈ S ∧ ∀ y ∈ S, val w y ≤ val w x}
def Correct (S : Set (Z m)) (O : Z m → Z m) : Prop := ∀ p, O p ∈ face S p
def Bdd (p : Z m) (B : ℤ) : Prop := ∀ i, |p i| ≤ B
end StrongFace

namespace StrongFace
def base (m : ℕ) : ℤ := 2 ^ ((m+2)^2)
def tol (m i : ℕ) := base m ^ (6*i+1)
def probe (m i : ℕ) := base m ^ 4 * tol m i
def scale (m : ℕ) := base m ^ 3 * tol m m
def budget (m : ℕ) := base m ^ 6 * tol m m
noncomputable def signOracle {m : ℕ} (w : R m) (z : Z m) : Bool :=
  decide (0 ≤ val w z)
variable {m : ℕ}
inductive Mixed (m : ℕ) where
  | done (b : Z m)
  | ask (r : Z m) (k : Z m → Mixed m)
  | batch (rs : Fin m → Bool → Z m) (k : (Fin m → Bool → Z m) → Mixed m)
  | sign (r : Z m) (k : Bool → Mixed m)
def Mixed.run (O : Z m → Z m) (g : Z m → Bool) : Mixed m → Z m
  | .done b => b
  | .ask r k => (k (O r)).run O g
  | .batch rs k => (k (fun j s => O (rs j s))).run O g
  | .sign r k => (k (g r)).run O g
/-- Two counters for the actual path and a common magnitude bound
for every price, sign query and the returned objective. -/
def Mixed.Safe (O : Z m → Z m) (g : Z m → Bool) (B : ℤ) :
    Mixed m → ℕ → ℕ → Prop
  | .done b, _, _ => Bdd b B
  | .ask r k, q, t => Bdd r B ∧ 1 ≤ q ∧ (k (O r)).Safe O g B (q-1) t
  | .batch rs k, q, t =>
    (∀ j s, Bdd (rs j s) B) ∧ 2*m ≤ q ∧
      (k (fun j s => O (rs j s))).Safe O g B (q-2*m) t
  | .sign r k, q, t =>
    Bdd r B ∧ 1 ≤ t ∧ (k (g r)).Safe O g B q (t-1)
def optCalls (m : ℕ) := (1 + 2*m*(m+1))*m
def signCalls (m : ℕ) := m*(m*((m+2)^2*(6*m+4)+4)+1)
def exponent (m : ℕ) := (m+2)^2 * (6*m+9) * (m+2)
def controller (m : ℕ) : Mixed m :=
  (by sorry : ChallengeHoleType.depth18 (Mixed m))
def exposeWith (O : Z m → Z m) (g : Z m → Bool) : Z m :=
  (controller m).run O g
noncomputable def expose (O : Z m → Z m) (w : R m) : Z m :=
  exposeWith O (signOracle w)

theorem binary_reduction (S : Set (Z m)) (O : Z m → Z m) (w : R m)
    (hs : Binary S) (ho : Correct S O) :
    (controller m).Safe O (signOracle w) (2^exponent m) (optCalls m) (signCalls m) ∧
    Bdd (expose O w) (2^exponent m) ∧ face S (expose O w) = opt S w := by
  sorry
end StrongFace

namespace StrongFace.Graph
open TriangleFreePublication
variable {n m : ℕ}
def encode (X : Word m) : Z m := fun i => if X i then 1 else 0
def output (mode : Bool) (X : Word m) : List Bool :=
  if mode then true :: List.ofFn X else List.ofFn X
def read (mode : Bool) (bits : List Bool) : Word m :=
  fun i => (if mode then bits.tail else bits).getD i.val false
def prices (p : Z m) : Vec m := fun i => (p i : ℚ)
variable (edge : Fin m → Fin n × Fin n)
def legal (mode : Bool) (X : Word m) : Prop :=
  if mode then factorFeasible edge X else feasible edge X
def family (mode : Bool) : Set (Z m) :=
  {x | ∃ X, legal edge mode X ∧ encode X = x}
def request (mode : Bool) (p : Z m) : List Bool :=
  mode :: MachineInput.graph edge (prices p)
def call (mode : Bool) (p : Z m) : List Bool :=
  BitMatch.machine 462 (request edge mode p)
def oracle (mode : Bool) (p : Z m) : Z m :=
  encode (read mode (call edge mode p))
end StrongFace.Graph

namespace StrongFace
open TriangleFreePublication
variable {n m : ℕ}
/-- An executable interface for any supplied sign function. The sign
of zero is nonnegative. The true answer is needed only on the tests made. -/
def optimizeWith (edge : Fin m → Fin n × Fin n) (mode : Bool)
    (g : Z m → Bool) : List Bool :=
  if mode = true ∧ Graph.call edge mode 0 = [false] then [false]
  else Graph.call edge mode (exposeWith (Graph.oracle edge mode) g)
/-- The only information about the real weights consists of answers to
exact binary tests of integer linear forms. -/
noncomputable def optimize (edge : Fin m → Fin n × Fin n) (mode : Bool)
    (w : R m) : List Bool :=
  optimizeWith edge mode (signOracle w)

theorem real_optimization (edge : Fin m → Fin n × Fin n)
    (ordered : ∀ i, (edge i).1 < (edge i).2) (simple : Function.Injective edge)
    (w : R m) :
    (∃ X, optimize edge false w = List.ofFn X ∧ feasible edge X ∧
      ∀ Y, feasible edge Y → realValue w Y ≤ realValue w X) ∧
    ((∃ X, optimize edge true w = true :: List.ofFn X ∧ factorFeasible edge X ∧
      ∀ Y, factorFeasible edge Y → realValue w Y ≤ realValue w X) ∨
     (optimize edge true w = [false] ∧ ¬ ∃ X, factorFeasible edge X)) := by
  sorry

theorem graph_exposure (edge : Fin m → Fin n × Fin n)
    (ordered : ∀ i, (edge i).1 < (edge i).2) (simple : Function.Injective edge)
    (mode : Bool) (w : R m)
    (hn : ∃ X, Graph.legal edge mode X) :
    let O := Graph.oracle edge mode
    let F := Graph.family edge mode
    (controller m).Safe O (signOracle w) (2^exponent m) (optCalls m) (signCalls m) ∧
    Bdd (expose O w) (2^exponent m) ∧ face F (expose O w) = opt F w := by
  sorry
end StrongFace

namespace StrongFace
variable {m : ℕ}

namespace AddMachine
/-- Instruction set over the real input. -/
inductive Op (m : ℕ) where
  | clear
  | twice
  | readAdd (i : Fin m)
  | plus
  | minus
variable {A : Type} [AddCommGroup A]
def step (w : Fin m → A) (s : A × A) : Op m → A × A
  | .clear => (s.1, 0)
  | .twice => (s.1, s.2 + s.2)
  | .readAdd i => (s.1, s.2 + w i)
  | .plus => (s.1 + s.2, s.2)
  | .minus => (s.1 - s.2, s.2)
def exec (w : Fin m → A) (s : A × A) (p : List (Op m)) : A × A :=
  p.foldl (step w) s
/-- Nat.bits returns the least significant bit first, so process the
tail before the head. -/
def digits (i : Fin m) : List Bool → List (Op m)
  | [] => [.clear]
  | b :: bs => digits i bs ++ (if b then [.twice, .readAdd i] else [.twice])
def piece (i : Fin m) (z : ℤ) : List (Op m) :=
  digits i z.natAbs.bits ++ [if z < 0 then .minus else .plus]
def assemble (z : Z m) : List (Fin m) → List (Op m)
  | [] => []
  | i :: is => assemble z is ++ piece i (z i)
def program (z : Z m) : List (Op m) := assemble z (List.finRange m)
end AddMachine
noncomputable def evalSign (w : R m) (z : Z m) : Bool × ℕ :=
  let p := AddMachine.program z
  let t := AddMachine.exec w (0,0) p
  (decide (0 ≤ t.1), p.length + 1)
end StrongFace

namespace StrongFace
variable {n m : ℕ}
inductive Event (m : ℕ) where
  | price (p : Z m)
  | form (z : Z m)
def block (qs : Fin m → Bool → Z m) : List (Event m) :=
  (List.ofFn fun i => Event.price (qs i false)) ++
  (List.ofFn fun i => Event.price (qs i true))
-- Keep the trace and run matchers separate, as in the two source modules.
set_option bootstrap.genMatcherCode false in
noncomputable def Mixed.trace (O : Z m → Z m) (g : Z m → Bool) : Mixed m → List (Event m)
  | .done _ => []
  | .ask r k => Event.price r :: (k (O r)).trace O g
  | .batch qs k => block qs ++ (k (fun j s => O (qs j s))).trace O g
  | .sign r k => Event.form r :: (k (g r)).trace O g
def Event.bounded (B : ℤ) : Event m → Prop
  | .price p | .form p => Bdd p B
def Event.isPrice : Event m → Bool
  | .price _ => true
  | .form _ => false
def prices (xs : List (Event m)) := (xs.filter Event.isPrice).length
def signs (xs : List (Event m)) := (xs.filter (fun x => !x.isPrice)).length
def Within (B : ℤ) (q t : ℕ) (xs : List (Event m)) : Prop :=
  (∀ a ∈ xs, a.bounded B) ∧ prices xs ≤ q ∧ signs xs ≤ t
noncomputable def schedule (edge : Fin m → Fin n × Fin n) (mode : Bool)
    (w : R m) : List (Event m) :=
  if mode = true ∧ Graph.call edge mode 0 = [false] then [.price 0]
  else
    let O := Graph.oracle edge mode
    [.price 0] ++ (controller m).trace O (signOracle w) ++ [.price (expose O w)]
noncomputable def Event.realWork (w : R m) : Event m → ℕ
  | .price _ => 0
  | .form z => (evalSign w z).2
def eventBudget (n m C D : ℕ) :=
  (optCalls m + 2) * (C * (n + m + m * (exponent m + 3) + 1)^D) +
  signCalls m * (m * (2 * exponent m + 4) + 1)

theorem exact_real_reduction :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      ∀ {n m : ℕ} (e : Fin m → Fin n × Fin n),
        (∀ i, (e i).1 < (e i).2) → Function.Injective e →
        ∀ (mode : Bool) (w : R m),
          let y := optimizeWith e mode (fun z => (evalSign w z).1)
          let xs := schedule e mode w
          let L := n + m + m * (exponent m + 3) + 1
          ((∃ X, y = Graph.output mode X ∧ Graph.legal e mode X ∧
            ∀ Y, Graph.legal e mode Y →
              TriangleFreePublication.realValue w Y ≤ TriangleFreePublication.realValue w X) ∨
            (mode = true ∧ y = [false] ∧ ¬ ∃ X, Graph.legal e mode X)) ∧
          Within (2^exponent m) (optCalls m+2) (signCalls m) xs ∧
          (∀ p, Event.price p ∈ xs →
            (Graph.request e mode p).length ≤ 3 * L^2 ∧
            tm.ComputesTidilyInTimeAndSpace (Graph.request e mode p) (Graph.call e mode p)
              (C * L^D) (C * L^D)) ∧
          prices xs * (C * L^D) + (xs.map (Event.realWork w)).sum ≤ eventBudget n m C D := by
  sorry
end StrongFace

namespace StrongFace
open TriangleFree (Vec weightBits commonDen ratBits)
variable {n m : ℕ}
/-- Executable rational realization of one comparison. -/
def rationalSign (w : Vec m) (z : Z m) : Bool :=
  decide (0 ≤ (AddMachine.exec w (0,0) (AddMachine.program z)).1)

theorem optimize_rational (e : Fin m → Fin n × Fin n) (mode : Bool) (w : Vec m) :
    optimizeWith e mode (rationalSign w) = optimize e mode (fun i => (w i : ℝ)) := by
  sorry

theorem graph_registers_rational (e : Fin m → Fin n × Fin n)
    (ho : ∀ i, (e i).1 < (e i).2) (hs : Function.Injective e)
    (mode : Bool) (w : Vec m) {z : Z m}
    (hz : Event.form z ∈ schedule e mode (fun i => (w i : ℝ)))
    {p q : List (AddMachine.Op m)} (hp : AddMachine.program z = p ++ q) :
    let D := commonDen w
    let L := exponent m + weightBits w
    0 < D ∧ D ≤ 2 ^ weightBits w ∧
    ∃ a b : ℤ, |a| < 2 ^ L ∧ |b| < 2 ^ L ∧
      ratBits ((a : ℚ) / D) ≤ 1 + 2 * (L+1) ∧
      ratBits ((b : ℚ) / D) ≤ 1 + 2 * (L+1) ∧
      AddMachine.exec (fun i => (w i : ℝ)) (0,0) p =
        ((a : ℝ) / D, (b : ℝ) / D) ∧
      AddMachine.exec w (0,0) p = ((a : ℚ) / D, (b : ℚ) / D) := by
  sorry
end StrongFace

namespace StrongFace
/-- The entries are stored by column. -/
structure Cofactors (m : ℕ) where
  D : ℤ
  v : Fin m → Z m

namespace Cofactors
def initial (m : ℕ) : Cofactors m := ⟨1, fun j i => if i = j then 1 else 0⟩
end Cofactors
end StrongFace

namespace StrongFace
abbrev Ix (m : ℕ) := Fin m
abbrev Mask (m : ℕ) := Finset (Fin m)
inductive Code (m : ℕ) : Type → Type → Type 1 where
  | copy {A} : Code m A A
  | left {A B} : Code m (A × B) A
  | right {A B} : Code m (A × B) B
  | both {A B C} : Code m A B → Code m A C → Code m A (B × C)
  | seq {A B C} : Code m A B → Code m B C → Code m A C
  | branch {A B} : Code m A Bool → Code m A B → Code m A B → Code m A B
  | byOpt {A B C} : Code m A (Option B) → Code m A C → Code m (A × B) C → Code m A C
  | putSome {A} : Code m A (Option A)
  | putNone {A B} : Code m A (Option B)
  | tab {A B} : Code m (A × Fin m) B → Code m A (Fin m → B)
  | get {B} : Code m ((Fin m → B) × Fin m) B
  | index {A} (i : Fin m) : Code m A (Fin m)
  | eqIx : Code m (Fin m × Fin m) Bool
  | bit {A} (b : Bool) : Code m A Bool
  | conj : Code m (Bool × Bool) Bool
  | inv : Code m Bool Bool
  | nilMask {A} : Code m A (Mask m)
  | allMask {A} : Code m A (Mask m)
  | member : Code m (Fin m × Mask m) Bool
  | mark : Code m (Fin m × Mask m) (Mask m)
  | z0 {A} : Code m A ℤ
  | z1 {A} : Code m A ℤ
  | add : Code m (ℤ × ℤ) ℤ
  | sub : Code m (ℤ × ℤ) ℤ
  | mul : Code m (ℤ × ℤ) ℤ
  | quot : Code m (ℤ × ℤ) ℤ
  | sgn : Code m ℤ ℤ
  | neg : Code m ℤ ℤ
  | lt : Code m (ℤ × ℤ) Bool
  | L {A} : Code m A ℤ
  | radix {A} : Code m A ℤ
  | probeAt : Code m (Mask m) ℤ
  | sumOn : Code m (Mask m × Z m) ℤ
  | dot : Code m (Z m × Z m) ℤ
  | asMat : Code m (Fin m → Z m) (Mat m)
  | rows : Code m (Mat m) (Fin m → Z m)
  | eye {A} : Code m A (Mat m)
  | initCof {A} : Code m A (Cofactors m)
  | fromCof : Code m (Cofactors m) (ℤ × (Fin m → Z m))
  | toCof : Code m (ℤ × (Fin m → Z m)) (Cofactors m)
  | ask : Code m (Z m) (Z m)
  | sign : Code m (Z m) Bool

namespace Code
variable {m : ℕ} {A B C : Type}
def eval (O : Z m → Z m) (g : Z m → Bool) : {A B : Type} → Code m A B → A → B
  | _, _, .copy, x => x
  | _, _, .left, x => x.1
  | _, _, .right, x => x.2
  | _, _, .both a b, x => (eval O g a x, eval O g b x)
  | _, _, .seq a b, x => eval O g b (eval O g a x)
  | _, _, .branch t a b, x => if eval O g t x then eval O g a x else eval O g b x
  | _, _, .byOpt t a b, x => match eval O g t x with
    | none => eval O g a x
    | some y => eval O g b (x,y)
  | _, _, .putSome, x => some x
  | _, _, .putNone, _ => none
  | _, _, .tab a, x => fun i => eval O g a (x,i)
  | _, _, .get, x => x.1 x.2
  | _, _, .index i, _ => i
  | _, _, .eqIx, x => decide (x.1 = x.2)
  | _, _, .bit b, _ => b
  | _, _, .conj, x => x.1 && x.2
  | _, _, .inv, x => !x
  | _, _, .nilMask, _ => ∅
  | _, _, .allMask, _ => Finset.univ
  | _, _, .member, x => decide (x.1 ∈ x.2)
  | _, _, .mark, x => insert x.1 x.2
  | _, _, .z0, _ => 0
  | _, _, .z1, _ => 1
  | _, _, .add, x => x.1 + x.2
  | _, _, .sub, x => x.1 - x.2
  | _, _, .mul, x => x.1 * x.2
  | _, _, .quot, x => x.1 / x.2
  | _, _, .sgn, x => x.sign
  | _, _, .neg, x => -x
  | _, _, .lt, x => decide (x.1 < x.2)
  | _, _, .L, _ => scale m
  | _, _, .radix, _ => (m:ℤ)*budget m + 1
  | _, _, .probeAt, x => probe m x.card
  | _, _, .sumOn, x => ∑ i ∈ x.1, x.2 i
  | _, _, .dot, x => x.1 ⬝ᵥ x.2
  | _, _, .asMat, x => Matrix.of x
  | _, _, .rows, x => fun i => x i
  | _, _, .eye, _ => 1
  | _, _, .initCof, _ => Cofactors.initial m
  | _, _, .fromCof, x => (x.D,x.v)
  | _, _, .toCof, x => ⟨x.1,x.2⟩
  | _, _, .ask, x => O x
  | _, _, .sign, x => g x
/-- Count all syntax nodes, with a copy for every array element and
both arms of each conditional. This is a static upper bound. An array
primitive or a call counts once. -/
def size : {A B : Type} → Code m A B → ℕ
  | _, _, .both a b => size a + size b + 1
  | _, _, .seq a b => size a + size b + 1
  | _, _, .branch t a b => size t + size a + size b + 1
  | _, _, .byOpt t a b => size t + size a + size b + 1
  | _, _, .tab a => m * (size a + 1) + 1
  | _, _, _ => 1
end Code
end StrongFace

namespace StrongFace.Code
variable {m : ℕ} {A B : Type}
/-- Store the outputs of the loop and their individual execution costs. -/
def tabulateCost (f : Fin m → B × ℕ) : (Fin m → B) × ℕ :=
  let table := Array.ofFn f
  let read := fun i : Fin m =>
    table[i.val]'(by simpa only [table, Array.size_ofFn] using i.isLt)
  (fun i => (read i).1, (∑ i : Fin m, ((read i).2 + 1)) + 1)

-- Keep the matchers for meter separate from eval, as in the two source modules.
-- Reserve the unused auxiliary name so the inner match keeps its module-local index.
private def meter.match_2 : Unit := ()
noncomputable section
set_option bootstrap.genMatcherCode false in
/-- Evaluate a program and charge the instructions on its executed path. -/
def meter (O : Z m → Z m) (g : Z m → Bool) : {A B : Type} → Code m A B → A → B × ℕ
  | _, _, .copy, x => (x, 1)
  | _, _, .left, x => (x.1, 1)
  | _, _, .right, x => (x.2, 1)
  | _, _, .both a b, x =>
    let u := meter O g a x
    let v := meter O g b x
    ((u.1, v.1), u.2 + v.2 + 1)
  | _, _, .seq a b, x =>
    let u := meter O g a x
    let v := meter O g b u.1
    (v.1, u.2 + v.2 + 1)
  | _, _, .branch t a b, x =>
    let u := meter O g t x
    let v := if u.1 then meter O g a x else meter O g b x
    (v.1, u.2 + v.2 + 1)
  | _, _, .byOpt t a b, x =>
    let u := meter O g t x
    let v := match u.1 with
      | none => meter O g a x
      | some y => meter O g b (x,y)
    (v.1, u.2 + v.2 + 1)
  | _, _, .putSome, x => (some x, 1)
  | _, _, .putNone, _ => (none, 1)
  | _, _, .tab a, x => tabulateCost (fun i => meter O g a (x,i))
  | _, _, .get, x => (x.1 x.2, 1)
  | _, _, .index i, _ => (i, 1)
  | _, _, .eqIx, x => (decide (x.1 = x.2), 1)
  | _, _, .bit b, _ => (b, 1)
  | _, _, .conj, x => (x.1 && x.2, 1)
  | _, _, .inv, x => (!x, 1)
  | _, _, .nilMask, _ => (∅, 1)
  | _, _, .allMask, _ => (Finset.univ, 1 + m)
  | _, _, .member, x => (decide (x.1 ∈ x.2), 1 + m)
  | _, _, .mark, x => (insert x.1 x.2, 1 + 2*m)
  | _, _, .z0, _ => (0, 1)
  | _, _, .z1, _ => (1, 1)
  | _, _, .add, x => (x.1 + x.2, 1)
  | _, _, .sub, x => (x.1 - x.2, 1)
  | _, _, .mul, x => (x.1 * x.2, 1)
  | _, _, .quot, x => (x.1 / x.2, 1)
  | _, _, .sgn, x => (x.sign, 1)
  | _, _, .neg, x => (-x, 1)
  | _, _, .lt, x => (decide (x.1 < x.2), 1)
  | _, _, .L, _ => (scale m, 1)
  | _, _, .radix, _ => ((m:ℤ)*budget m + 1, 1)
  | _, _, .probeAt, x => (probe m x.card, 1 + m)
  | _, _, .sumOn, x => (∑ i ∈ x.1, x.2 i, 1 + 2*m + 2*x.1.card)
  | _, _, .dot, x => (x.1 ⬝ᵥ x.2, 1 + 4*m)
  | _, _, .asMat, x => (Matrix.of x, 1)
  | _, _, .rows, x => (fun i => x i, 1)
  | _, _, .eye, _ => (1, 1 + m*(1 + 2*m))
  | _, _, .initCof, _ => (Cofactors.initial m, 2 + m*(1 + 2*m))
  | _, _, .fromCof, x => ((x.D,x.v), 1)
  | _, _, .toCof, x => (⟨x.1,x.2⟩, 1)
  | _, _, .ask, x => (O x, 1)
  | _, _, .sign, x => (g x, 1)
/-- A simultaneous upper bound for the cost of each primitive. -/
def primitiveCost (m : ℕ) : ℕ := 2 + 4*m + 2*(m*m)

theorem eval_cost (O : Z m → Z m) (g : Z m → Bool) (p : Code m A B) (x : A) :
    (meter O g p x).1 = eval O g p x ∧
    (meter O g p x).2 ≤ p.size * primitiveCost m := by
  sorry
def compiled (m : ℕ) : Code m Unit (Z m) :=
  (by sorry : ChallengeHoleType.depth20 (Code m Unit (Z m)))
def sizeBound (m : ℕ) :=
  9 + m * (217 +
    (14 + m * (40*m + 84 + ((m+2)^2*(6*m+4)+1)*(46*m+51))) +
    2 * (m*22+1) +
    (m+1) * (2*m*(m*73+86)+1 + (131*m^2+22*m+17)) +
    (48*m^2+48*m+1) + (48*m^3+60*m^2+24*m+5) + 176*m + 61*m^2)

theorem size_compiled (m : ℕ) : (compiled m).size = sizeBound m := by
  sorry
def steps (m : ℕ) := sizeBound m * primitiveCost m
end
end StrongFace.Code

namespace StrongFace
variable {m : ℕ}
/-- An explicit range check at both external interfaces. Arbitrary
inputs to a port can now be serviced at the same polynomial cost. -/
def clip (z : Z m) : Z m :=
  fun i => min (2^exponent m) (max (-(2^exponent m)) (z i))
noncomputable def reduceWith (O : Z m → Z m) (g : Z m → Bool) : Z m × ℕ :=
  Code.meter (O ∘ clip) (g ∘ clip) (Code.compiled m) ()

theorem compiled_reduction (S : Set (Z m)) (O : Z m → Z m) (w : R m)
    (hs : Binary S) (ho : Correct S O) :
    let r := reduceWith O (signOracle w)
    r.1 = expose O w ∧ r.2 ≤ Code.steps m ∧ Bdd r.1 (2^exponent m) ∧
      face S r.1 = opt S w := by
  sorry
end StrongFace

namespace StrongFace
variable {n m : ℕ}
noncomputable def solveWith (e : Fin m → Fin n × Fin n) (mode : Bool)
    (g : Z m → Bool) : List Bool × ℕ :=
  if mode = true ∧ Graph.call e mode (clip 0) = [false] then ([false],1)
  else
    let r := reduceWith (Graph.oracle e mode) g
    (Graph.call e mode (clip r.1), r.2 + 2)

theorem solve_correct (e : Fin m → Fin n × Fin n)
    (ho : ∀ i, (e i).1 < (e i).2) (hs : Function.Injective e)
    (mode : Bool) (w : R m) :
    (solveWith e mode (signOracle w)).1 = optimize e mode w := by
  sorry

theorem solve_rational (e : Fin m → Fin n × Fin n)
    (ho : ∀ i, (e i).1 < (e i).2) (hs : Function.Injective e)
    (mode : Bool) (w : TriangleFree.Vec m) :
    (solveWith e mode (rationalSign w)).1 =
      optimize e mode (fun i => (w i : ℝ)) := by
  sorry

theorem clipped_registers (w : TriangleFree.Vec m) (z : Z m)
    {p q : List (AddMachine.Op m)} (hp : AddMachine.program (clip z) = p ++ q) :
    let D := TriangleFree.commonDen w
    let L := exponent m + TriangleFree.weightBits w
    0 < D ∧ D ≤ 2 ^ TriangleFree.weightBits w ∧
    ∃ a b : ℤ, |a| < 2 ^ L ∧ |b| < 2 ^ L ∧
      TriangleFree.ratBits ((a : ℚ) / D) ≤ 1 + 2*(L+1) ∧
      TriangleFree.ratBits ((b : ℚ) / D) ≤ 1 + 2*(L+1) ∧
      AddMachine.exec w (0,0) p = ((a : ℚ) / D, (b : ℚ) / D) := by
  sorry
def allowance (n m C D : ℕ) :=
  1 + (4*m+1) + (2 + m * (2*exponent m+4) + 1) +
    C * (n + m + m * (exponent m + 3) + 1)^D
def totalAllowance (n m C D : ℕ) :=
  (Code.steps m + 2) * allowance n m C D

theorem metered_graph_optimization :
    ∃ (k C D : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
      ∀ {n m : ℕ} (e : Fin m → Fin n × Fin n),
        (∀ i, (e i).1 < (e i).2) → Function.Injective e →
        ∀ (mode : Bool) (w : R m),
          let r := solveWith e mode (fun z => (evalSign w z).1)
          let L := n + m + m * (exponent m + 3) + 1
          ((∃ X, r.1 = Graph.output mode X ∧ Graph.legal e mode X ∧
            ∀ Y, Graph.legal e mode Y →
              TriangleFreePublication.realValue w Y ≤ TriangleFreePublication.realValue w X) ∨
            (mode = true ∧ r.1 = [false] ∧ ¬ ∃ X, Graph.legal e mode X)) ∧
          r.2 ≤ Code.steps m + 2 ∧
          (∀ z, Bdd (clip z) (2^exponent m) ∧
            (evalSign w (clip z)).2 ≤ m * (2*exponent m+4) + 1 ∧
            (Graph.request e mode (clip z)).length ≤ 3 * L^2 ∧
            tm.ComputesTidilyInTimeAndSpace (Graph.request e mode (clip z))
              (Graph.call e mode (clip z)) (C * L^D) (C * L^D)) ∧
          r.2 * allowance n m C D ≤ totalAllowance n m C D := by
  sorry
end StrongFace
