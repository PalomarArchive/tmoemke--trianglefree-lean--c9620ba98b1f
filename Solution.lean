-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import TriangleFree.QueryTime
public import TriangleFree.IndexSize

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
  let G : TriangleFree.Graph n m := ⟨edge, ordered, simple⟩
  have hM : G.Feasible M := hm
  let L := G.build k M
  have hsmall := G.build_entries (by omega : 0 < k) M
  refine ⟨TriangleFree.Graph.indexedDim n m k,
    TriangleFree.Graph.indexedRows n m k, L.edgeRow, L.auxRow,
    TriangleFree.Graph.indexedDim_poly n m k,
    TriangleFree.Graph.indexedRows_poly n m k,
    hsmall.1, hsmall.2, ?_⟩
  intro y
  exact G.build_exact hk hM y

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

private theorem encodeDigits_eq (k n : ℕ) :
    encodeDigits k n = TriangleFree.encodeDigits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [encodeDigits, TriangleFree.encodeDigits, ih]

private theorem encodeRat_eq (q : ℚ) : encodeRat q = TriangleFree.encodeRat q := by
  simp only [encodeRat, TriangleFree.encodeRat, encodeNat, TriangleFree.encodeNat,
    encodeDigits_eq]

private theorem encodeLP_eq {p r : ℕ} (A : TriangleFree.Lp p r) :
    encodeLP A.row A.rhs A.obj = A.encode := by
  have er : encodeRat = TriangleFree.encodeRat := funext encodeRat_eq
  simp only [encodeLP, TriangleFree.Lp.encode, dimension, TriangleFree.Lp.dimension, er]
  rfl

private theorem maxCode_eq (v : Option ℚ) : maxCode v = TriangleFree.maxCode v := by
  cases v <;> simp only [maxCode, TriangleFree.maxCode, encodeRat_eq]

private theorem lpAnswer_eq {p r : ℕ} (A : TriangleFree.Lp p r) (v : Option ℚ) :
    lpAnswer A.row A.rhs A.obj v = A.Answers v := by
  cases v <;> rfl

private theorem lpFeasible_eq {p r : ℕ} (A : TriangleFree.Lp p r) :
    lpFeasible A.row A.rhs = A.Feasible := rfl

private theorem weightBits_eq (w : Vec m) : weightBits w = TriangleFree.weightBits w := rfl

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

namespace Driver
variable {n m : ℕ} (G : TriangleFree.Graph n m)

abbrev modelA (M : Word m) := (G.build 3391 M).edgeRow
abbrev modelB (M : Word m) := (G.build 3391 M).auxRow

private theorem eq_normalRows {d r : ℕ} (L : Word m → TriangleFree.Lift m d r)
    (M : Word m) :
    normalRows G.edge (fun M => (L M).edgeRow) (fun M => (L M).auxRow) M =
      G.normalRows M (L M) := by
  rfl

private theorem encodeRows_eq {p r : ℕ} (R : Rows p r) (w : Vec p) :
    encodeRows R w = (TriangleFree.Lp.ofRows R w).encode :=
  encodeLP_eq (TriangleFree.Lp.ofRows R w)

private theorem sectionCode_eq_aux {d r : ℕ} (L : Word m → TriangleFree.Lift m d r)
    (w : Vec m) (M : Word m) :
    sectionCode G.edge (fun M => (L M).edgeRow) (fun M => (L M).auxRow) w M =
      G.callBits L w (.sectionLP M) := by
  rw [sectionCode, eq_normalRows, encodeRows_eq]
  rfl

private theorem faceCode_eq_aux {d r : ℕ} (L : Word m → TriangleFree.Lift m d r)
    (w : Vec m) (M : Word m) (v : ℚ) (Z : Finset (Fin m)) :
    faceCode G.edge (fun M => (L M).edgeRow) (fun M => (L M).auxRow) w M v Z =
      G.callBits L w (.faceLP M v Z) := by
  rw [faceCode, eq_normalRows, encodeRows_eq]
  rfl

private theorem sectionCode_eq (w : Vec m) (M : Word m) :
    sectionCode G.edge (modelA G) (modelB G) w M =
      G.callBits (G.build 3391) w (.sectionLP M) :=
  sectionCode_eq_aux G (G.build 3391) w M

private theorem faceCode_eq (w : Vec m) (M : Word m) (v : ℚ) (Z : Finset (Fin m)) :
    faceCode G.edge (modelA G) (modelB G) w M v Z =
      G.callBits (G.build 3391) w (.faceLP M v Z) :=
  faceCode_eq_aux G (G.build 3391) w M v Z

private theorem decodeNat_eq (b : List Bool) : decodeNat b = TriangleFree.decodeNat b := by
  induction b using decodeNat.induct with
  | case1 => rfl
  | case2 b s ih => simp only [decodeNat, TriangleFree.decodeNat, ih]
  | case3 => simp only [decodeNat, TriangleFree.decodeNat]

private theorem decodeRat_eq (b : List Bool) : decodeRat b = TriangleFree.decodeRat b := by
  cases b <;> simp only [decodeRat, TriangleFree.decodeRat, decodeNat_eq]

private theorem readMaxCode_eq (b : List Bool) : readMaxCode b = TriangleFree.readMaxCode b := by
  cases b with
  | nil => rfl
  | cons hd s => cases hd <;> simp only [readMaxCode, TriangleFree.readMaxCode, decodeRat_eq]

private theorem parse_eq (b : List Bool) :
    parse b = (match TriangleFree.readMaxCode b with
      | some (v,[]) => v
      | _ => none) := by
  rw [parse, readMaxCode_eq]
  cases TriangleFree.readMaxCode b with
  | none => rfl
  | some p => obtain ⟨v,l⟩ := p; cases l <;> rfl

private theorem factorWeights_eq (w : Vec m) :
    factorWeights G.edge w = G.factorWeights w := by
  rfl

end Driver

namespace Driver
variable {n m : ℕ} (G : TriangleFree.Graph n m) (w : Vec m)
variable {α : Type}

private theorem sweep_run (s : Service) (M : Word m) (v : ℚ)
    (finish : Finset (Fin m) → Protocol α)
    (xs : List (Fin m)) (Z : Finset (Fin m)) (log : List (TriangleFree.Counted.Call m)) :
    run s (sweep G.edge (modelA G) (modelB G) w M v finish xs Z)
      (log.map (G.callBits (G.build 3391) w)) =
      let r := TriangleFree.Counted.scan M v
        (fun Y => s (G.callBits (G.build 3391) w (.faceLP M v Y)) == [true]) xs Z log
      run s (finish r.1) (r.2.map (G.callBits (G.build 3391) w)) := by
  induction xs generalizing Z log with
  | nil => rfl
  | cons i is ih =>
    rw [sweep,run,faceCode_eq]
    exact ih _ (.faceLP M v (insert i Z) :: log)

private theorem step_run (s : Service) (x : Vector Bool m)
    (finish : Vector Bool m → Protocol α) (log : List (TriangleFree.Counted.Call m)) :
    run s (step G.edge (modelA G) (modelB G) w x finish)
      (log.map (G.callBits (G.build 3391) w)) =
      let r := TriangleFree.Counted.update (G.driver (TriangleFree.Service.oracle s) w 3391) x log
      run s (finish r.1) (r.2.map (G.callBits (G.build 3391) w)) := by
  let M := x.get
  let q := G.callBits (G.build 3391) w (.sectionLP M)
  let log' := TriangleFree.Counted.Call.sectionLP M :: log
  simp only [step,run,sectionCode_eq,TriangleFree.Counted.update,TriangleFree.Graph.driver,
    TriangleFree.Graph.oracleReply]
  change _ = let r := TriangleFree.Counted.next M log' ((match TriangleFree.readMaxCode (s q) with
    | some (v,[]) => v
    | _ => none).map
    (fun v => (v, fun Y => s (G.callBits (G.build 3391) w (.faceLP M v Y)) == [true])))
    run s (finish r.1) (r.2.map (G.callBits (G.build 3391) w))
  rw [← parse_eq]
  cases parse (s q) with
  | none => rfl
  | some v =>
    by_cases pos : 0 < v
    · simp only [Option.map_some,TriangleFree.Counted.next,ite_eq_left pos]
      exact sweep_run G w s M v _ _ _ log'
    · simp only [Option.map_some,TriangleFree.Counted.next,ite_eq_right pos]
      rfl

private theorem loop_run (s : Service) (finish : Vector Bool m → Protocol α) (k : ℕ)
    (x : Vector Bool m) (log : List (TriangleFree.Counted.Call m)) :
    run s (loop G.edge (modelA G) (modelB G) w finish k x)
      (log.map (G.callBits (G.build 3391) w)) =
      let r := TriangleFree.Counted.untilFixed (G.driver (TriangleFree.Service.oracle s) w 3391)
        k x log
      run s (finish r.1) (r.2.map (G.callBits (G.build 3391) w)) := by
  induction k generalizing x log with
  | zero => rfl
  | succ k ih =>
    rw [loop,step_run]
    simp only [TriangleFree.Counted.untilFixed]
    split
    · rfl
    · exact ih _ _

private theorem solve_run (finish : Word m → α) (s : Service) :
    execute (solve G.edge (modelA G) (modelB G) w finish) s =
      let result := G.matching (TriangleFree.Service.oracle s) w 3391
      (finish result.1, result.2.map (G.callBits (G.build 3391) w)) := by
  have e := loop_run G w s (fun x => Protocol.done (finish x.get)) (rounds m)
    (Vector.ofFn emptyWord) []
  simp only [List.map_nil,run] at e
  simp only [solve,execute,e,TriangleFree.Graph.matching,TriangleFree.Counted.optimize,List.map_reverse]
  rfl

/-- The new independent driver executes the real reduction, for arbitrary
reply strings; the interpreter log records precisely the original calls. -/
theorem faithful_matching (s : Service) :
    execute (matching G.edge (modelA G) (modelB G) w) s =
      let result := G.matching (TriangleFree.Service.oracle s) w 3391
      (result.1, result.2.map (G.callBits (G.build 3391) w)) := by
  exact solve_run G w id s

theorem faithful_factor (s : Service) :
    execute (factor G.edge (modelA G) (modelB G) w) s =
      let result := G.factor (TriangleFree.Service.oracle s) w 3391
      (result.1, result.2.map (G.callBits (G.build 3391) (G.factorWeights w))) := by
  unfold factor
  rw [factorWeights_eq]
  exact solve_run G (G.factorWeights w)
    (fun X => if ∀ v, G.degree X v = 2 then some X else none) s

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
  let G : TriangleFree.Graph n m := ⟨edge, ordered, simple⟩
  refine ⟨TriangleFree.Graph.indexedDim n m 3391,
    TriangleFree.Graph.indexedRows n m 3391, Driver.modelA G, Driver.modelB G,
    TriangleFree.Graph.indexedDim_poly n m 3391,
    TriangleFree.Graph.indexedRows_poly n m 3391, ?_, ?_, ?_, ?_⟩
  · intro M
    exact (G.build_entries (by omega : 0 < 3391) M).1
  · intro M
    exact (G.build_entries (by omega : 0 < 3391) M).2
  · intro M hm y
    exact G.build_exact (k := 3391) le_rfl hm y
  · intro s w h
    have service : TriangleFree.Service.ExactLP s := by
      constructor
      · intro p r A ha
        have ha' : ∃ v, lpAnswer A.row A.rhs A.obj v := by
          simpa only [lpAnswer_eq] using ha
        simpa only [lpAnswer_eq, encodeLP_eq, maxCode_eq] using
          h.1 p r A.row A.rhs A.obj ha'
      · intro p r A
        simpa only [lpFeasible_eq, encodeLP_eq] using h.2 p r A.row A.rhs A.obj
    rw [Driver.faithful_matching G w s, Driver.faithful_factor G w s]
    have opt := G.optimize_graph s w service
    obtain ⟨⟨_, ht⟩,⟨_, hf⟩⟩ := G.binary_reduction s w (k := 3391) le_rfl service
    refine ⟨⟨opt.1.1, opt.1.2, ?_⟩, ⟨opt.2.1, opt.2.2, ?_⟩⟩
    · refine ⟨?_, ?_, ?_⟩
      · simpa only [List.length_map] using ht.calls
      · simpa only [List.flatMap_map, id, weightBits_eq] using ht.requests
      · simpa only [List.flatMap_map, weightBits_eq] using ht.responses
    · refine ⟨?_, ?_, ?_⟩
      · simpa only [List.length_map] using hf.calls
      · simpa only [List.flatMap_map, id, weightBits_eq] using hf.requests
      · simpa only [List.flatMap_map, weightBits_eq] using hf.responses

end TriangleFreePublication
