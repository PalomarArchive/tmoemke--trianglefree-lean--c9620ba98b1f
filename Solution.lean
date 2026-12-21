-- SPDX-License-Identifier: Apache-2.0
module


public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
public import BitMatch.Theorem
public import BitMatch.StrongSeparation
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Bits
public import Solution.ScalarExtension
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

private theorem rd_map (f : ℝ →ₗ[ℚ] ℚ) (a : Vec m) (y : RealVec m) :
    f (realDot a y) = dot a (fun i => f (y i)) := by
  unfold realDot dot
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Rat.smul_def, map_smul, smul_eq_mul]

private theorem rd_cast (a y : Vec m) :
    realDot a (fun i => (y i : ℝ)) = (dot a y : ℝ) := by
  simp [realDot, dot]

private theorem rd_add (a : Vec m) (y z : RealVec m) :
    realDot a (y + z) = realDot a y + realDot a z := by
  simp [realDot, mul_add, Finset.sum_add_distrib]

private theorem rd_smul (a : Vec m) (c : ℝ) (y : RealVec m) :
    realDot a (c • y) = c * realDot a y := by
  simp only [realDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem to_real_directions {d r : ℕ} (A : Fin r → Vec m) (B : Fin r → Vec d)
    (M : Word m) (exactQ : ∀ y : Vec m,
        (localRows edge M y ∧
          ∃ z : Vec d, ∀ i, dot (A i) y + dot (B i) z ≤ 0) →
        directionCone edge M y)
    (y : RealVec m) (hy : realProjection edge M A B y) :
    realDirectionCone edge M y := by
  classical
  obtain ⟨hn,hv,z,hr⟩ := hy
  let vslack := fun v => -realDot (incidence edge v) y
  let rslack := fun i => -(realDot (A i) y + realDot (B i) z)
  let s := (Finset.univ.image y ∪ Finset.univ.image vslack) ∪ Finset.univ.image rslack
  refine RationalExtension.transfer y s (realDirectionCone edge M) ?_ ?_ ?_ ?_
  · exact ⟨0,fun _ _ => le_rfl,by ext; simp⟩
  · intro f hf
    have inS (i) : y i ∈ s := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem y (Finset.mem_univ i)))
    have hn' (i) (hi : M i = false) := hf _ (inS i) (hn i hi)
    have hv' (v) (h : degree edge M v = 2) :
        dot (incidence edge v) (fun i => f (y i)) ≤ 0 := by
      have h' := hf (vslack v) (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem vslack (Finset.mem_univ v)))) (neg_nonneg.mpr (hv v h))
      simpa only [vslack,map_neg,neg_nonneg,rd_map] using h'
    have hr' (i) : dot (A i) (fun j => f (y j)) + dot (B i) (fun j => f (z j)) ≤ 0 := by
      have h' := hf (rslack i) (Finset.mem_union_right _
        (Finset.mem_image_of_mem rslack (Finset.mem_univ i))) (neg_nonneg.mpr (hr i))
      simpa only [rslack,map_neg,neg_nonneg,map_add,rd_map] using h'
    obtain ⟨t,ht,he⟩ := exactQ _ ⟨⟨hn',hv'⟩,fun i => f (z i),hr'⟩
    refine ⟨fun X => (t X : ℝ),fun X hX => Rat.cast_nonneg.mpr (ht X hX),?_⟩
    funext i
    simpa using congrArg (fun q : ℚ => (q : ℝ)) (congrFun he i)
  · rintro u v ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨fun X => a X + b X,fun X hX => add_nonneg (ha X hX) (hb X hX),?_⟩
    funext i
    simp [add_mul, Finset.sum_add_distrib]
  · rintro c u hc ⟨a,ha,rfl⟩
    refine ⟨fun X => c * a X,fun X hX => mul_nonneg hc (ha X hX),?_⟩
    funext i
    simp [mul_assoc, Finset.mul_sum]

private theorem to_real_projection {d r : ℕ} (A : Fin r → Vec m) (B : Fin r → Vec d)
    (M : Word m) (exactQ : ∀ y : Vec m, directionCone edge M y →
      localRows edge M y ∧ ∃ z : Vec d, ∀ i, dot (A i) y + dot (B i) z ≤ 0)
    (y : RealVec m) (hy : realDirectionCone edge M y) :
    realProjection edge M A B y := by
  classical
  obtain ⟨t,ht,he⟩ := hy
  refine RationalExtension.transfer y ((family edge).image t) (realProjection edge M A B) ?_ ?_ ?_ ?_
  · exact ⟨fun _ _ => le_rfl,fun _ _ => by simp [realDot],0,fun _ => by simp [realDot]⟩
  · intro f hf
    let u : Vec m := fun i => f (y i)
    have hu : directionCone edge M u := by
      refine ⟨fun X => f (t X),fun X hX => hf _ (Finset.mem_image_of_mem t hX) (ht X hX),?_⟩
      funext i
      unfold u
      rw [he]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Rat.cast_sub, mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
    obtain ⟨⟨hn,hv⟩,z,hr⟩ := exactQ u hu
    refine ⟨fun i hi => Rat.cast_nonneg.mpr (hn i hi),?_,fun i => (z i : ℝ),?_⟩
    · intro v h
      rw [rd_cast]
      exact Rat.cast_nonpos.mpr (hv v h)
    · intro i
      rw [rd_cast,rd_cast,← Rat.cast_add]
      exact Rat.cast_nonpos.mpr (hr i)
  · rintro u v ⟨hu,huv,z,hz⟩ ⟨hv,hvv,w,hw⟩
    refine ⟨fun i hi => add_nonneg (hu i hi) (hv i hi),?_,z + w,?_⟩
    · intro j hj
      rw [rd_add]
      exact add_nonpos (huv j hj) (hvv j hj)
    · intro i
      rw [rd_add,rd_add,add_add_add_comm]
      exact add_nonpos (hz i) (hw i)
  · rintro c u hc ⟨hu,hv,z,hz⟩
    refine ⟨fun i hi => mul_nonneg hc (hu i hi),?_,c • z,?_⟩
    · intro j hj
      rw [rd_smul]
      exact mul_nonpos_of_nonneg_of_nonpos hc (hv j hj)
    · intro i
      rw [rd_smul,rd_smul,← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos hc (hz i)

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
  obtain ⟨d,r,A,B,hd,hr,ha,hb,hQ⟩ := exact_bounded_incumbent_cone edge ordered simple M hm k hk
  refine ⟨d,r,A,B,hd,hr,ha,hb,hQ,fun y => ?_⟩
  exact ⟨to_real_directions edge A B M (fun x => (hQ x).mp) y,
    to_real_projection edge A B M (fun x => (hQ x).mpr) y⟩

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

abbrev modelA (M : Word m) := (G.build 462 M).edgeRow
abbrev modelB (M : Word m) := (G.build 462 M).auxRow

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
      G.callBits (G.build 462) w (.sectionLP M) :=
  sectionCode_eq_aux G (G.build 462) w M

private theorem faceCode_eq (w : Vec m) (M : Word m) (v : ℚ) (Z : Finset (Fin m)) :
    faceCode G.edge (modelA G) (modelB G) w M v Z =
      G.callBits (G.build 462) w (.faceLP M v Z) :=
  faceCode_eq_aux G (G.build 462) w M v Z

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
      (log.map (G.callBits (G.build 462) w)) =
      let r := TriangleFree.Counted.scan M v
        (fun Y => s (G.callBits (G.build 462) w (.faceLP M v Y)) == [true]) xs Z log
      run s (finish r.1) (r.2.map (G.callBits (G.build 462) w)) := by
  induction xs generalizing Z log with
  | nil => rfl
  | cons i is ih =>
    rw [sweep,run,faceCode_eq]
    exact ih _ (.faceLP M v (insert i Z) :: log)

private theorem step_run (s : Service) (x : Vector Bool m)
    (finish : Vector Bool m → Protocol α) (log : List (TriangleFree.Counted.Call m)) :
    run s (step G.edge (modelA G) (modelB G) w x finish)
      (log.map (G.callBits (G.build 462) w)) =
      let r := TriangleFree.Counted.update (G.driver (TriangleFree.Service.oracle s) w 462) x log
      run s (finish r.1) (r.2.map (G.callBits (G.build 462) w)) := by
  let M := x.get
  let q := G.callBits (G.build 462) w (.sectionLP M)
  let log' := TriangleFree.Counted.Call.sectionLP M :: log
  simp only [step,run,sectionCode_eq,TriangleFree.Counted.update,TriangleFree.Graph.driver,
    TriangleFree.Graph.oracleReply]
  change _ = let r := TriangleFree.Counted.next M log' ((match TriangleFree.readMaxCode (s q) with
    | some (v,[]) => v
    | _ => none).map
    (fun v => (v, fun Y => s (G.callBits (G.build 462) w (.faceLP M v Y)) == [true])))
    run s (finish r.1) (r.2.map (G.callBits (G.build 462) w))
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
      (log.map (G.callBits (G.build 462) w)) =
      let r := TriangleFree.Counted.untilFixed (G.driver (TriangleFree.Service.oracle s) w 462)
        k x log
      run s (finish r.1) (r.2.map (G.callBits (G.build 462) w)) := by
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
      let result := G.matching (TriangleFree.Service.oracle s) w 462
      (finish result.1, result.2.map (G.callBits (G.build 462) w)) := by
  have e := loop_run G w s (fun x => Protocol.done (finish x.get)) (rounds m)
    (Vector.ofFn emptyWord) []
  simp only [List.map_nil,run] at e
  simp only [solve,execute,e,TriangleFree.Graph.matching,TriangleFree.Counted.optimize,List.map_reverse]
  rfl

/-- The new independent driver executes the real reduction, for arbitrary
reply strings; the interpreter log records precisely the original calls. -/
theorem faithful_matching (s : Service) :
    execute (matching G.edge (modelA G) (modelB G) w) s =
      let result := G.matching (TriangleFree.Service.oracle s) w 462
      (result.1, result.2.map (G.callBits (G.build 462) w)) := by
  exact solve_run G w id s

theorem faithful_factor (s : Service) :
    execute (factor G.edge (modelA G) (modelB G) w) s =
      let result := G.factor (TriangleFree.Service.oracle s) w 462
      (result.1, result.2.map (G.callBits (G.build 462) (G.factorWeights w))) := by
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
  let G : TriangleFree.Graph n m := ⟨edge, ordered, simple⟩
  refine ⟨TriangleFree.Graph.indexedDim n m 462,
    TriangleFree.Graph.indexedRows n m 462, Driver.modelA G, Driver.modelB G,
    TriangleFree.Graph.indexedDim_poly n m 462,
    TriangleFree.Graph.indexedRows_poly n m 462, ?_, ?_, ?_, ?_⟩
  · intro M
    exact (G.build_entries (by omega : 0 < 462) M).1
  · intro M
    exact (G.build_entries (by omega : 0 < 462) M).2
  · intro M hm y
    exact G.build_exact (k := 462) le_rfl hm y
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
    obtain ⟨⟨_, ht⟩,⟨_, hf⟩⟩ := G.binary_reduction s w (k := 462) le_rfl service
    refine ⟨⟨opt.1.1, opt.1.2, ?_⟩, ⟨opt.2.1, opt.2.2, ?_⟩⟩
    · refine ⟨?_, ?_, ?_⟩
      · simpa only [List.length_map] using ht.calls
      · simpa only [List.flatMap_map, id, weightBits_eq] using ht.requests
      · simpa only [List.flatMap_map, weightBits_eq] using ht.responses
    · refine ⟨?_, ?_, ?_⟩
      · simpa only [List.length_map] using hf.calls
      · simpa only [List.flatMap_map, id, weightBits_eq] using hf.requests
      · simpa only [List.flatMap_map, weightBits_eq] using hf.responses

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
  obtain ⟨f,k,C,D,Q,hQ,tm,ok,raw,run⟩ := BitMatch.turing_machine
  refine ⟨f,k,C,D,Q,hQ,tm,raw,?_⟩
  intro n m edge ordered simple w
  let G : TriangleFree.Graph n m := ⟨edge,ordered,simple⟩
  refine ⟨?_,ok G w⟩
  intro mode
  exact ⟨(BitMatch.Outer.input_length_bounds G w mode).1,
    BitMatch.Outer.input_length_le G w mode,run G w mode⟩

noncomputable def realValue {m : ℕ} (w : Fin m → ℝ) (X : Word m) :=
  ∑ i, w i * (bit (X i) : ℝ)

/-- A single bounded integral price vector preserves all weak comparisons,
including ties, for all edge subsets simultaneously. The extra coordinate
is the margin required for each strict comparison. -/
theorem short_integral_prices {m : ℕ} (w : Fin m → ℝ) :
    ∃ p : Fin m → ℤ, (∀ i, |p i| ≤ ((m+1).factorial : ℤ)) ∧
      ∀ X Y, value (fun i => (p i : ℚ)) X ≤ value (fun i => (p i : ℚ)) Y ↔
        realValue w X ≤ realValue w Y := by
  classical
  let R := {r : Word m × Word m // realValue w r.1 ≤ realValue w r.2}
  let strict (r : R) := realValue w r.val.1 < realValue w r.val.2
  let gap (r : R) := if strict r then realValue w r.val.2 - realValue w r.val.1 else 1
  have pos (r) : 0 < gap r := by
    unfold gap
    split
    · exact sub_pos.mpr ‹strict r›
    · exact one_pos
  obtain ⟨r₀,_,hmin⟩ := Finset.univ.exists_min_image gap
    ⟨⟨(fun _ => false, fun _ => false),le_rfl⟩, Finset.mem_univ _⟩
  let A (r : R) : Fin (m+1) → ℤ := Fin.cons (if strict r then 1 else 0)
      (fun i => TriangleFree.Strong.incidence r.val.1 i - TriangleFree.Strong.incidence r.val.2 i)
  have small (r : R) (i) : |A r i| ≤ 1 := by
    cases i using Fin.cases with
    | zero => by_cases h : strict r <;> simp [A,h]
    | succ i =>
      cases h : r.val.1 i <;> cases k : r.val.2 i <;>
        simp [A,TriangleFree.Strong.incidence,h,k]
  have eval (r : R) (z : Fin (m+1) → ℝ) :
      TriangleFree.Strong.castRow (A r) ⬝ᵥ z =
        (if strict r then z 0 else 0) +
          (realValue (fun i => z i.succ) r.val.1 - realValue (fun i => z i.succ) r.val.2) := by
    simp [A,TriangleFree.Strong.castRow,dotProduct,Fin.sum_univ_succ,realValue,
      TriangleFree.Strong.incidence,bit,sub_mul,Finset.sum_sub_distrib,ite_mul,apply_ite (fun x : ℚ => (x : ℝ)),mul_ite]
  let z : Fin (m+1) → ℝ := Fin.cons (gap r₀) w
  have ok (r : R) : TriangleFree.Strong.castRow (A r) ⬝ᵥ z ≤ 0 := by
    simp only [eval,z,Fin.cons_zero,Fin.cons_succ]
    split
    · have h := hmin r (Finset.mem_univ _)
      rw [show gap r = _ from ite_eq_left ‹strict r›] at h
      linarith
    · simpa using sub_nonpos.mpr r.property
  obtain ⟨p,hp,hrow,ht⟩ := TriangleFree.Strong.shortDirection A small
    (Pi.single 0 1) z ok (by simpa [z] using pos r₀)
  let q := fun i : Fin m => (p i.succ : ℚ)
  have t : 0 < TriangleFree.Strong.castRow p 0 := by
    simpa using ht
  have h (r : R) : (if strict r then TriangleFree.Strong.castRow p 0 else 0) +
      ((value q r.val.1 : ℝ) - (value q r.val.2 : ℝ)) ≤ 0 := by
    simpa [eval,value,q,realValue,TriangleFree.Strong.castRow] using hrow r
  refine ⟨fun i => p i.succ,fun i => hp _,fun X Y => ?_⟩
  change value q X ≤ value q Y ↔ _
  constructor
  · intro hxy
    by_contra! hlt
    have hr := h ⟨(Y,X),hlt.le⟩
    simp only [strict,hlt,ite_true] at hr
    linarith [Rat.cast_le (K := ℝ) |>.mpr hxy]
  · intro hxy
    have hr := h ⟨(X,Y),hxy⟩
    apply (Rat.cast_le (K := ℝ)).mp
    split at hr <;> linarith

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
  obtain ⟨f,k,C,D,Q,hQ,tm,raw,run⟩ := exact_optimization_on_turing_machine
  refine ⟨f,k,C,D,Q,hQ,tm,raw,?_⟩
  intro m w
  obtain ⟨p,_,hq⟩ := short_integral_prices w
  let q : Vec m := fun i => (p i : ℚ)
  refine ⟨q,hq,?_⟩
  intro n edge ordered simple
  obtain ⟨cost,⟨X,out,hX,best⟩,factor⟩ := run edge ordered simple q
  refine ⟨cost,⟨X,out,hX,fun Y hY => (hq Y X).mp (best Y hY)⟩,?_⟩
  rcases factor with ⟨Z,ans,hZ,opt⟩ | impossible
  · exact Or.inl ⟨Z,ans,hZ,fun Y hY => (hq Y Z).mp (opt Y hY)⟩
  · exact Or.inr impossible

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
  obtain ⟨k,C,D,Q,hQ,tm,raw,run⟩ :=
    BitMatch.Outer.tidy_input BitMatch.Rank.separator_time
  refine ⟨BitMatch.Rank.separator,k,C,D,Q,hQ,tm,raw,?_⟩
  intro n m edge ordered simple x mode
  let G : TriangleFree.Graph n m := ⟨edge,ordered,simple⟩
  refine ⟨(BitMatch.Outer.input_length_bounds G x mode).1,
    BitMatch.Outer.input_length_le G x mode,run G x mode,?_⟩
  have he : polytope (if mode then factorFeasible edge else feasible edge) =
      TriangleFree.Strong.hull (BitMatch.Rank.family G mode) := by
    have e (F : Word m → Prop) : polytope F = TriangleFree.Strong.hull F := by
      unfold polytope TriangleFree.Strong.hull
      apply congrArg (convexHull ℝ)
      apply congrArg Set.range
      funext M i
      cases h : M.val i <;> simp [TriangleFree.Strong.vertex,TriangleFree.Strong.castRow,
        TriangleFree.Strong.incidence,h]
    exact e _
  rw [he]
  rcases BitMatch.Rank.separator_spec G x mode with hin|⟨q,b,ans,ne,valid,sep⟩
  · exact .inl hin
  · exact .inr ⟨q,b,ans,ne,valid,sep⟩

end TriangleFreePublication
