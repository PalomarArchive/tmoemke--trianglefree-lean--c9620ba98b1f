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

/--
There are functions returning an optimal matching and an optimal factor
(or a correct infeasibility indication), with polynomially bounded
recorded exact-LP request and response streams, for every correct service
and every signed rational weight vector. The proof uses the executable
graph reduction as the witnesses. The existence statement and the trace
bounds do not constitute a formal machine-time or oracle-machine
semantics theorem. The source also proves construction-test bounds and
conditional total LP-subroutine time bounds.
-/
theorem exact_optimization_with_bounded_traces
    (ordered : ∀ i, (edge i).1 < (edge i).2)
    (simple : Function.Injective edge) :
    ∃ (matching : Service → Vec m → Word m × List (List Bool))
      (factor : Service → Vec m → Option (Word m) × List (List Bool)),
      ∀ (s : Service) (w : Vec m), exactService s →
      let X := matching s w
      let F := factor s w
      (feasible edge X.1 ∧ (∀ Y, feasible edge Y → value w Y ≤ value w X.1) ∧
        traceBounds n s w X.2) ∧
      ((F.1 = none ↔ ¬ ∃ Y, factorFeasible edge Y) ∧
        (∀ Y, F.1 = some Y →
          factorFeasible edge Y ∧ ∀ Z, factorFeasible edge Z → value w Z ≤ value w Y) ∧
        traceBounds n s w F.2) := by
  let G : TriangleFree.Graph n m := ⟨edge, ordered, simple⟩
  let matching : Service → Vec m → Word m × List (List Bool) := fun s w =>
    let run := G.matching (TriangleFree.Service.oracle s) w 3391
    (run.1, run.2.map (G.callBits (G.build 3391) w))
  let factor : Service → Vec m → Option (Word m) × List (List Bool) := fun s w =>
    let run := G.factor (TriangleFree.Service.oracle s) w 3391
    (run.1, run.2.map (G.callBits (G.build 3391) (G.factorWeights w)))
  refine ⟨matching, factor, ?_⟩
  intro s w h
  have service : TriangleFree.Service.ExactLP s := by
    constructor
    · intro p r A ha
      have ha' : ∃ v, lpAnswer A.row A.rhs A.obj v := by
        simpa only [lpAnswer_eq] using ha
      simpa only [lpAnswer_eq, encodeLP_eq, maxCode_eq] using
        h.1 p r A.row A.rhs A.obj ha' 
    · intro p r A
      simpa only [lpFeasible_eq, encodeLP_eq] using h.2 p r A.row A.rhs A.obj
  have opt := G.optimize_graph s w service
  obtain ⟨⟨_, ht⟩, ⟨_, hf⟩⟩ := G.binary_reduction s w (k := 3391) le_rfl service
  refine ⟨⟨opt.1.1, opt.1.2, ?_⟩, ⟨opt.2.1, opt.2.2, ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [matching, List.length_map] using ht.calls
    · simpa only [matching, List.flatMap_map, id, weightBits_eq] using ht.requests
    · simpa only [matching, List.flatMap_map, weightBits_eq] using ht.responses
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [factor, List.length_map] using hf.calls
    · simpa only [factor, List.flatMap_map, id, weightBits_eq] using hf.requests
    · simpa only [factor, List.flatMap_map, weightBits_eq] using hf.responses

end TriangleFreePublication
