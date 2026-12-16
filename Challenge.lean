-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order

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
integer k at least 3391, its rational feasible-direction cone is exactly
the projection of a homogeneous rational linear system with the displayed
polynomial bounds on auxiliary variable and row counts. The additional
elementary rows number at most m+n. The lift coefficients are bounded
integers. For fixed k the bounds are polynomial in graph size.

This theorem is the polyhedral core of the optimization algorithm, not a
claim that an efficient machine model or LP solver has been formalized.
-/
theorem exact_bounded_incumbent_cone
    (ordered : ∀ i, (edge i).1 < (edge i).2)
    (simple : Function.Injective edge)
    (M : Word m) (hm : feasible edge M) (k : ℕ) (hk : 3391 ≤ k) :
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

def weightBits (w : Vec m) : ℕ :=
  m + (∑ i, ((w i).num.natAbs.log2 + 1)) + ∑ i, ((w i).den.log2 + 1)

def traceBounds (n : ℕ) (s : Service) (w : Vec m)
    (requests : List (List Bool)) : Prop :=
  requests.length ≤ 4 * (m+1) * m^2 * (m.log2+1) ∧
  (requests.flatMap id).length ≤
    4 * (36*(11+(3391 : ℕ).log2)*26244^(2*3391) * (n+m+weightBits w+1)^(10*3391+6)) ∧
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
This does not bound the time of elementary operations or of the LP service.
-/
theorem exact_optimization_with_lp_programs
    (ordered : ∀ i, (edge i).1 < (edge i).2)
    (simple : Function.Injective edge) :
    ∃ (d r : ℕ) (A : Word m → Fin r → Vec m) (B : Word m → Fin r → Vec d),
      d ≤ 26244^3391 * (n+m+1)^(5*3391) ∧
      r ≤ (4*26244^3391) * (n+m+1)^(5*3391+1) ∧
      (∀ M i j, smallEntry 3391 (A M i j)) ∧
      (∀ M i j, smallEntry 3391 (B M i j)) ∧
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

end TriangleFreePublication
