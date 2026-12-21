-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree
meta import TriangleFree

/-! Executable sanity checks on small binary families. -/
open TriangleFree

private def zero3 : Word 3 := fun _ => false
private def pair3 (i : Fin 3) : Word 3 := fun j => decide (i ≠ j)
private def pairs : Finset (Word 3) := {zero3, pair3 0, pair3 1, pair3 2}
private def ones : Vec 3 := fun _ => 1
private def signed : Vec 3 := fun i => if i = 0 then -5 else 1 / 3

-- Three optimal rays tie. The first accepted zero forces the other two bits.
#guard advance zero3 (referenceReply pairs ones zero3) == pair3 0
#guard run (referenceReply pairs signed) zero3 (rounds 3) == pair3 0
#guard advance zero3 (referenceReply pairs (fun _ => -1) zero3) == zero3
#guard (referenceReply {zero3} signed zero3).isNone
#guard rounds 0 == 0
#guard rounds 1 == 2
#guard optimize (referenceReply pairs signed) zero3 1000000 == pair3 0

-- One improving step takes three face calls. The final section stops the run.
#guard (Counted.optimize (referenceReply pairs signed) zero3 1000000).2.length == 5
#guard (Counted.optimize (referenceReply pairs signed) zero3 1000000).1 == pair3 0
#guard (Counted.optimize (referenceReply {zero3} signed) zero3 4).2.length == 1

-- The two triangles share their first edge. Each word alone is feasible.
private def diamondEdges (i : Fin 5) : Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,2)
  | 3 => (0,3)
  | _ => (1,3)
private def diamond : Graph 4 5 :=
  ⟨diamondEdges, by decide, by unfold Function.Injective; decide⟩
private def rim : Word 5 := fun i => decide (i ≠ 0)
private def spine : Word 5 := Graph.single 0

#guard diamond.checkWord rim && diamond.checkWord spine
#guard !diamond.checkWord (fun i => decide (i.val < 3))
#guard diamond.checkBranches rim spine
#guard (diamond.checkTriangles rim spine).card == 2
#guard (diamond.checkReach rim spine {0,1,2} 1).card == 2
#guard (diamond.checkComp rim spine {0,1,2}).card == 4

-- Signed rational weights and both bonus components.
#guard diamond.factorWeights (fun i => if i = 0 then -1 else 1/3) 0 == 17/3
#guard ratBits (-17/3) == 8

-- The table enumerator uses bounded subsets, even at dimension zero.
#guard ((Query.Table.fin 5).sets 2).entries.length == 16
#guard ((Query.Table.fin 0).sets 462).entries.length == 1

-- Both copies agree with an empty incumbent. All four slack labels must be zero.
private def neutral (tag : Fin 3) : Finset (Fin 4 × Graph.Star 5) :=
  {(0, diamond.encodeStar (diamond.double_feasible diamond.empty_feasible) (fun _ _ => tag) 0)}
#guard diamond.checkStar (neutral 1)
#guard diamond.checkSign (diamond.double Graph.emptyWord) (neutral 1)
#guard !diamond.checkSign (diamond.double Graph.emptyWord) (neutral 0)
#guard diamond.accept Graph.emptyWord (neutral 1)
#guard !diamond.accept Graph.emptyWord (neutral 0)

-- A single vertex with no edges has 4·3^8 possible answers.
#guard Graph.indexedDim 1 0 1 == 26245
#guard Graph.indexedRows 1 0 1 == 104980

-- A small matrix test keeps the alphabet Boolean.
private def tinySpec : Query.Spec (Fin 1) Bool 1 :=
  ⟨fun _ => 0, fun _ a => a, fun _ => True⟩
private def tinyLift : Lift 1 3 14 :=
  (Query.Table.fin 1).matrix Query.Table.flags tinySpec Graph.emptyWord 1 (fun _ => true)
#guard tinyLift.auxRow 0 0 == -1
#guard tinyLift.auxRow 6 0 == -1
#guard tinyLift.auxRow 6 1 == 1
#guard tinyLift.edgeRow 12 0 == 1
#guard tinyLift.auxRow 12 1 == -1

-- Normalization, objective locking and a zero-coordinate trial on one edge.
private def oneEdge : Graph 2 1 :=
  ⟨fun _ => (0,1), by decide, by unfold Function.Injective; decide⟩
private def tinyFace := oneEdge.faceLP Graph.emptyWord tinyLift (fun _ => -5/3) (-5/3) {0}
#guard tinyFace.row 14 0 == -1
#guard tinyFace.rhs 17 == 1
#guard tinyFace.row 19 0 == -5/3
#guard tinyFace.rhs 20 == 5/3
#guard tinyFace.row 21 0 == -1
#guard tinyFace.row 22 0 == 1

#guard diamond.accept Graph.emptyWord (neutral 1)
#guard !diamond.accept Graph.emptyWord (neutral 0)
#guard ((Query.Table.fin 5).countedBounded 2).2 == 43

-- Both endpoints report a new edge. In each copy a slack bit disappears.
-- Equal labels on the two ends of the edge violate orientation.
private def edgeAnswer (rev : Bool) : Graph.Star 5 :=
  let part : Graph.Small 5 := ⟨{0}, by simp⟩
  let tags := fun j : Fin 8 =>
    if j = 0 ∨ j = 5 then (if rev then 0 else 2 : Fin 3)
    else if j = 2 ∨ j = 3 then (if rev then 2 else 0 : Fin 3)
    else 1
  (part,part,true,false,tags)

set_option synthInstance.maxSize 1024 in
private def edgeReport (rev : Bool) : Finset (Fin 4 × Graph.Star 5) :=
  {(0,edgeAnswer false),(1,edgeAnswer rev)}
#guard diamond.accept Graph.emptyWord (edgeReport true)
#guard !diamond.accept Graph.emptyWord (edgeReport false)

-- Inspect both rows of the screened lift at the full budget.
private def noEdges : Graph 0 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
private def firstColumn (n : ℕ) : Option ℚ :=
  if h : n < Graph.indexedRows 0 0 462 then
    if g : 0 < Graph.indexedDim 0 0 462 then
      some ((noEdges.build 462 Graph.emptyWord).auxRow ⟨n,h⟩ ⟨0,g⟩)
    else none
  else none
#guard firstColumn 0 == some (-1)
#guard firstColumn 1 == some 0
#guard firstColumn 2 == none

-- Report the common spine against the four-cycle. The two odd vertices
-- carry opposite unit nets on the full two-triangle component.
private def spineAnswer (v : Fin 4) : Graph.Star 5 :=
  let center := decide (v.val < 2)
  let part : Graph.Small 5 := if center then ⟨{0}, by simp⟩ else ⟨∅, by simp⟩
  let tags := fun j : Fin 8 =>
    let positive := if center then j.val % 4 < 2 else j.val % 4 = 1 ∨ j.val % 4 = 2
    let invert := decide (v = 1 ∨ v = 3) != decide (4 ≤ j.val)
    if decide positive != invert then (2 : Fin 3) else 0
  (part,part,true,!center,tags)

set_option synthInstance.maxSize 1024 in
private def spineReport : Finset (Fin 4 × Graph.Star 5) :=
  Finset.univ.image fun v => (v,spineAnswer v)
#guard diamond.accept rim spineReport

-- Prefix decoding preserves the unused suffix, even with negative input.
#guard decodeRat (encodeRat (-17/3) ++ [false,true]) == some (-17/3,[false,true])
#guard readMaxCode (maxCode (some (-17/3))) == some (some (-17/3),[])
#guard readMaxCode (maxCode none) == some (none,[])
#guard (match Lp.decode tinyFace.encode with
  | none => false
  | some (A,tail) => Lp.code A == tinyFace.encode && tail.isEmpty)

-- No LP request is made when the graph has no edges.
private def noRequests : Service := fun _ => []
private def isolated : Graph 1 0 :=
  ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
#guard (noEdges.maximumFactor noRequests (fun _ => 0)).isSome
#guard (isolated.maximumFactor noRequests (fun _ => 0)).isNone
#guard (noEdges.matching (Service.oracle noRequests) (fun _ => 0) 462).2.isEmpty

-- The consecutive and distance-two edges form a chain of exactly
-- twenty triangles. Deleting its last chord leaves nineteen.
private def longChain : Graph 22 41 where
  edge := fun i => if h : i.val < 21 then (⟨i.val,by omega⟩,⟨i.val+1,by omega⟩)
          else (⟨i.val-21,by omega⟩,⟨i.val-19,by omega⟩)
  ordered := by intro i; split <;> simp only [Fin.lt_def] <;> omega
  simple := by
    intro i j
    dsimp only
    split <;> split <;> simp only [Prod.mk.injEq,Fin.mk.injEq] <;> omega
#guard longChain.checkBranches (fun _ => true) Graph.emptyWord
#guard (longChain.checkTriangles (fun _ => true) Graph.emptyWord).card == 20
#guard !longChain.accept (fun _ => true) ∅
#guard !longChain.accept (fun i => i.val != 40) ∅

-- Eleven consecutive chords induce thirteen vertices in the component.
-- A twelfth violates the size bound even though the transcript is empty.
#guard longChain.checkBranches (fun i => decide (i.val < 33)) Graph.emptyWord
#guard longChain.accept (fun i => decide (i.val < 32)) ∅
#guard !longChain.accept (fun i => decide (i.val < 33)) ∅

-- A pair at distance one violates the criterion, even for the zero table.
example : ¬ TwoMax ({(fun _ => false), (fun _ => true)} : Finset (Word 1))
    (fun _ => (0 : ℚ)) := by
  intro h
  have even := even_of_exchange (exchange_iff_twoMax.mpr h) (fun _ => false)
    (by simp) (fun _ => true) (by simp)
  simp [TriangleFree.dist] at even

-- A real perturbation still gives exchange on the free terminals.
example {n m : ℕ} (W : Dual.Wires n m) (S : Dual.Domain n m)
    (F : Dual.Table n m ℚ) (d : Dual.Port n m → ℝ)
    (h : ∀ v, Exchange (S v) (F v)) :
    Exchange (ParitySystem.boundaries W S) (ParitySystem.score W S (Dual.perturb F d)) :=
  (ParitySystem.valuation W (Search.exchange_perturb F d h)).2.1

-- A residual instance with no exterior targets must have a second row.
-- That row cuts off a maximizer at the actual prices of the first row.
open TriangleFree.Dual in
example {n m : ℕ} {W : Wires n m} {S : Domain n m} {F : Table n m ℚ}
    {d : Port n m → ℝ} (Q : Search.Continuation W S F d) (empty : Q.D = ∅) :
    ∃ (r : Row n m) (Y : Assignment n m), r ≠ Q.B.C.markSet Q.B.word ∧
      ValidRows W (insert r {Q.B.C.markSet Q.B.word}) ∧
      (∀ v, MaxWord (S v) (priced (perturb F d) {Q.B.C.markSet Q.B.word}
        (Q.π + Q.σ) (fun _ => Q.fee) v) (Y v)) ∧ ∀ t ∈ r, readTest Y t = 0 := by
  rcases Q.next with ⟨Y,hy,bad⟩ | cyc
  · have sub := hy.subset
    rw [empty] at sub
    exact (bad (Search.faults_empty.mp (Finset.subset_empty.mp sub))).elim
  obtain ⟨N⟩ := cyc
  obtain ⟨Y,best,_,zero,_⟩ := N.violated (Search.priced_perturb _ _ _) Q.paid
  exact ⟨N.row,Y,N.distinct,N.valid,best,zero⟩

-- A hit with at most two target ports leaves no disagreement.
open TriangleFree.Dual in
example {n m : ℕ} {W : Wires n m} {S : Domain n m} {G K : Table n m ℝ}
    {D : Finset (Port n m)} (B : Search.FirstCycle W S G D)
    {ρ : Port n m → ℝ} {fee : ℝ} {Y : Assignment n m}
    (h : B.Repaired K ρ fee Y) (small : D.card ≤ 2) :
    Dual.Exact W S K {B.C.markSet B.word} Y := by
  have count := h.two_saved
  rw [B.count] at count
  have agree : Agrees W Y := Search.faults_empty.mp (Finset.card_eq_zero.mp (by omega))
  exact (h.toAugmented.terminal agree).optimal

-- A fresh row separates the reference from every feasible original word.
open TriangleFree.Dual TriangleFree.Search in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) (fresh : X.Fresh) {Y : Assignment n m}
    (feas : Feasible W D Y) :
    ∃ a : Port n m, X.L.marked a ∧ X.p a = 0 ∧ X.A a.1 a.2 = false ∧
      X.B.project Y a.1 a.2 = true := by
  obtain ⟨g,hg,zero,_⟩ := fresh
  obtain ⟨a,ha,one⟩ := X.B.hits_all feas g hg
  exact ⟨a,⟨g,hg,ha⟩,(zero a ha).1,(zero a ha).2,one⟩

-- The old cap bounds every law obeying the enlarged history.
open TriangleFree.Dual TriangleFree.Search in
example {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} {T : X.L.Round k} {r : Port n m} (step : X.Step T Y r)
    {μ : Table n m ℝ} (law : Admissible W D Y.H μ) :
    expect D μ K ≤ X.value := (Y.bound law).trans_eq step.cap

-- A terminal maximizing lift attains each earlier frozen fiber maximum.
open TriangleFree.Dual TriangleFree.Search in
example {n m i : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X Y : Position W D K} (h : Position.Stack X Y i) {U : Assignment n m}
    (peak : ∀ v, MaxWord (D v) (priced K Y.H Y.payment.π Y.payment.fee v) (U v)) :
    X.Attains U := h.pull (Y.attains_of_peak peak)

-- One interior test supplies a single original word at both prices.
open TriangleFree.Dual TriangleFree.Search in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    (X : Position W D K) {q : Port n m → ℝ} {c : Port n m → Bool}
    (act : Active X.L X.S X.G q X.A c) (p : Port n m)
    (mid : ∃ V, MaxWord (X.S p.1) (motion (X.current p.1) (X.slope q p.1) (1/2)) V ∧
      V p.2 = false) :
    ∃ U, MaxWord (D p.1) (X.paid p.1) U ∧ MaxWord (D p.1) ((X.refresh act).paid p.1) U ∧
      X.B.f p.1 U p.2 = false :=
  X.common_zero act p ((X.interior_iff act p (s := 1/2) (by norm_num) (by norm_num)).mp mid)

-- Both endpoints of the segment have the same original maximizing zero witness.
open TriangleFree.Dual TriangleFree.Search in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X : Position W D K} {d : Port n m → ℝ} {t : ℝ} (seg : X.LiveSegment d t)
    {p : Port n m} (hp : X.L.marked p) :
    ∃ B, MaxWord (D p.1) (X.paid p.1) B ∧ X.B.f p.1 B p.2 = false ∧
      MaxWord (D p.1) ((X.refresh (seg.keep t seg.positive.le le_rfl)).paid p.1) B := by
  obtain ⟨B,h,zero,all⟩ := seg.common p hp
  exact ⟨B,h,zero,all t seg.positive.le le_rfl⟩

-- A phase with no centers at its start must resolve the chosen fault.
open TriangleFree.Dual TriangleFree.Search in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {X : Position W D K} {A : Assignment n m} (feas : Feasible W D A)
    (mid : X.Between) (empty : X.L.groups = ∅) {p : Port n m} (hp : p ∈ X.defects) :
    ∃ Y : Position W D K, Y.Between ∧ Y.value ≤ X.value ∧ Y.defects.card + 2 ≤ X.defects.card := by
  obtain ⟨bad,entry⟩ := mid.start hp
  obtain ⟨_,Y,_,_,_,done,le,_⟩ := entry.first_phase feas empty
  exact ⟨Y,done.2.2.1,le,done.2.1.saves hp entry.toReady⟩

-- At arity three, positive paid histories can be decoded at any depth.
open TriangleFree.Dual TriangleFree.Search in
example {n : ℕ} {W : Wires n 3} {D : Domain n 3} {K : Table n 3 ℝ}
    {Q X : Position W D K} (base : Q.Bare) (hist : Q.PaidPath X) (agree : X.Aligned) :
    ∃ A, Dual.Exact W D K X.H A := by
  obtain ⟨A,_,_,_,opt⟩ := hist.exact_small_arity base agree le_rfl
  exact ⟨A,opt⟩

-- Decoder with no gate-arity bound or constraint on repetitions.
open TriangleFree.Dual TriangleFree.Search in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P X : Position W D K} (base : P.Bare) (hist : P.PaidPath X) (agree : X.Aligned) :
    ∃ A, X.B.project A = X.A ∧ Feasible W D A ∧ Dual.Exact W D K X.H A := by
  obtain ⟨A,eq,good,_,dual⟩ := hist.exact base agree
  exact ⟨A,eq,good,dual⟩

-- Every history witnessing this failure must have both a zero and a positive row.
open TriangleFree.Dual TriangleFree.Search in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P V : Position W D K} (block : P.NoStaticCut V) :
    ∃ a ∈ V.H, ∃ b ∈ V.H, a ≠ b ∧ V.payment.fee a = 0 ∧ 0 < V.payment.fee b := by
  obtain ⟨Z,_,_,_,rfl,_,_,_,⟨J,h⟩,all⟩ := block
  obtain ⟨_,_,post,⟨a,ha,zero⟩,b,hb,out,pos⟩ := (all J h).2
  exact ⟨a,post.subset ha,b,hb,fun eq => out (eq ▸ ha),zero,pos⟩

-- A successful replay search certifies the original gates.
open TriangleFree.Dual TriangleFree.Search in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}
    {P : Position W D K} {A : Assignment n m} (feas : Feasible W D A)
    (blank : P.Blank) (mid : P.Between) (ok : ¬P.UnresolvedOrder) :
    ∃ H B, Dual.Exact W D K H B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,dual⟩ := (Position.replay_search feas blank mid).resolve_right ok
  exact ⟨_,_,dual⟩

-- The old blocked-reversal branch alone can never explain a rational gap.
open TriangleFree.Dual TriangleFree.Search in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {F : Table n m ℚ}
    {A : Assignment n m} (exchange : ∀ v, Exchange (D v) (F v)) (feas : Feasible W D A)
    (fail : ¬∃ R B, Dual.Exact W D F R B) :
    ∃ d, IndependentOn Finset.univ d ∧ ∃ P : Position W D (perturb F d), P.Blank ∧
      P.Between ∧ P.PrefixStop ∧ P.UnresolvedOrder := by
  obtain ⟨ε,pos,all⟩ := necessary_order exchange feas fail
  obtain ⟨d,ind,small,_⟩ := generic_perturbations D F pos
  obtain ⟨_,⟨P,blank,mid⟩,blocked⟩ := all d ind small
  exact ⟨d,ind,P,blank,mid,blocked P blank mid⟩

-- No collision, height-order or restoration assumption is supplied.
open TriangleFree.Dual in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {F : Table n m ℚ}
    {A : Assignment n m} (ex : ∀ v, Exchange (D v) (F v)) (good : Feasible W D A) :
    ∃ R B, Dual.Exact W D F R B :=
  Search.laminar_dual ex good

-- A strict gap with only wire consistency forces a positive row fee.
open TriangleFree.Dual in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {F μ : Table n m ℚ}
    {A : Assignment n m} (ex : ∀ v, Exchange (D v) (F v)) (good : Feasible W D A)
    (localLaw : LocalLaw W D μ)
    (gap : ∀ B, Feasible W D B → eval B F < expect D μ F) :
    ∃ (R : Family n m) (C : Certificate W D F R), ValidRows W R ∧
      (∃ B, Tight C B) ∧ ∃ r ∈ R, 0 < C.fee r := by
  obtain ⟨R,C,_,valid,pos,⟨B,h⟩,_⟩ := rational_certificate ex good
  refine ⟨R,C,valid,⟨B,h⟩,?_⟩
  rcases Finset.eq_empty_or_nonempty R with empty | ⟨r,hr⟩
  · have law : Admissible W D R μ := ⟨localLaw,by simp [empty]⟩
    exact ((gap _ h.feasible).not_ge ((tight_bound valid h).2.2 μ law)).elim
  exact ⟨r,hr,pos _ hr⟩

-- The certificate is chosen before the optimum, including in a tie.
open TriangleFree.Dual in
example {n m : ℕ} {W : Wires n m} {D : Domain n m} {F : Table n m ℚ}
    {A : Assignment n m} (ex : ∀ v, Exchange (D v) (F v)) (good : Feasible W D A) :
    ∃ (R : Family n m) (C : Certificate W D F R), R.card ≤ n*m ∧ ValidRows W R ∧
      ∀ B, Feasible W D B → (∀ U, Feasible W D U → eval U F ≤ eval B F) →
        eval B F = bound C := by
  obtain ⟨R,C,small,valid,_,_,all⟩ := rational_certificate ex good
  exact ⟨R,C,small,valid,fun B hb opt => tight_value ((all B hb).mpr opt)⟩

-- At arity zero the family is empty, even with arbitrarily many gates.
open TriangleFree.Dual in
example {n : ℕ} {W : Wires n 0} {D : Domain n 0} {F : Table n 0 ℚ}
    {A : Assignment n 0} (good : Feasible W D A) :
    ∃ B, Dual.Exact W D F ∅ B := by
  have ex : ∀ v, Exchange (D v) (F v) := fun _ _ _ _ _ i => Fin.elim0 i
  obtain ⟨R,B,le,_,h⟩ := Search.bounded_dual ex good
  have eq : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using le))
  exact ⟨B,eq ▸ h⟩

-- The hierarchy uses a positive budget also on the empty graph.
example (G : Graph 0 0) :
    Exact G.family Graph.emptyWord (G.cone Graph.emptyWord (G.system 1 Graph.emptyWord)) :=
  exact_at ((G.mem_family _).mpr G.empty_feasible)
    (G.system_complete G.empty_feasible (by decide) (by decide))

-- At any feasible incumbent the forward inclusion holds already at one question.
example {n m : ℕ} (G : Graph n m) {M : Word m} (hm : G.Feasible M)
    (N : Word m) (hn : G.Feasible N) :
    G.cone M (G.system 1 M) (ray M N) :=
  G.system_forward hm (by decide) (ray_mem M ((G.mem_family _).mpr hn))

-- The width proof does not need a global triangle-free assumption.
example {n m : ℕ} (G : Graph n m) {M : Word m} (hm : G.Feasible M)
    (bags : G.WidthBelow 3) : Exact G.family M (G.cone M (G.system 3 M)) :=
  exact_at ((G.mem_family _).mpr hm) (G.system_width hm (by decide) bags)

-- Conversely, the ordinary comparison has no width hypothesis.
example {n m : ℕ} (G : Graph n m) {M : Word m} (hm : G.Feasible M)
    (h : ∀ i j l, ¬ G.Triangle i j l) :
    Exact G.family M (G.cone M (G.system 3 M)) :=
  exact_at ((G.mem_family _).mpr hm) (G.system_free hm (by decide) h)

-- One nonzero direction at this budget would yield a critical objective
-- if it separated the two cones.
example {n m : ℕ} (G : Graph n m) {M : Word m} (hm : G.Feasible M) :
    Exact G.family M (G.cone M (G.system 4 M)) ↔ ¬G.Violation 4 M :=
  G.exact_iff_no_violation hm (by decide)

-- A triangle gate gives the same signed value as the physical edge set.
open TriangleFree.TriangleGate in
example {Z : Word 3} (h : Proper Z) :
    value (fun i => prices signed (vertex i)) (encode (deg Z)) = value signed Z :=
  (triangle_encode h).2.2 signed

-- The full budget discharges all geometric conditions on the input graph.
example {n m : ℕ} (G : Graph n m) (w : Vec m) (solve : Solver m)
    (lp : ∀ M ∈ G.family, Correct M (G.cone M (G.system (n+1) M)) w (solve M)) :
    Best G.family w (optimize solve Graph.emptyWord (rounds m)) :=
  G.system_matching (k := n+1) w solve (by omega) (.inr (.inr (by omega))) lp

-- No restriction on the size or exterior of the component.
open TriangleFree.Graph.Visible in
example {n m : ℕ} (G : Graph n m) {M N : Word m} {A : Finset (Fin n)}
    (hm : G.Feasible M) (hn : G.Feasible N) (rigid : G.Rigid M N)
    (t : Tri (G.unionAdj M N) A) :
    (oddVerts (G.paint M) (G.paint N) (Link (G.unionAdj M N) A)
      (component (G.unionAdj M N) A)).card ≤ 2 :=
  G.visible_two hm hn rigid t

-- A closed transcript inherits the full bound through the LP screen.
open TriangleFree.Graph.Visible in
example {n m : ℕ} (G : Graph n m) {M : Word m} {s : Finset (Fin n × Graph.Star m)}
    (h : G.Screen M s) : G.Paired M s := h.paired

-- One choice of labels passes all four tests on every restriction.
example {n m : ℕ} (G : Graph n m) {M : Word m} {B : Graph.DoubleWord n m}
    (hm : G.Feasible M) (hb : G.DoubleFeasible B)
    (hi : Indecomposable G.doubleFamily (G.double M) B) :
    ∃ tags, ∀ s, Query.Reports (G.encodeStar hb tags) s → G.FourTests M s := by
  obtain ⟨tags,h⟩ := G.screen_reports hm hb hi
  exact ⟨tags,fun s r => G.allow_iff_four.mp ⟨G.encode_ok hb tags r,h s r⟩⟩

open TriangleFree.Graph.Visible in
example {n m : ℕ} (G : Graph n m) {M : Word m} {A : Finset (Fin n)}
    {s : Finset (Fin n × Graph.Star m)} (h : G.Screen M s)
    (t : Tri (G.unionAdj M (Graph.reported s)) A) : G.Oriented M A s :=
  G.oriented_of_screen h t

-- One partition works for every subset of changes and every signed price.
example {n m : ℕ} (G : Graph n m) {T : Finset G.Page} {X Y : Word m}
    (a : ∀ v, G.degree X v ≤ 2) (b : ∀ v, G.degree Y v ≤ 2)
    (x : G.Avoids T X) (y : G.Avoids T Y) :
    ∃ C, G.Conformal T X Y C ∧ ∀ D ⊆ C, ∀ w,
      value w (Graph.patch X Y (D.biUnion id)) + value w (Graph.patch Y X (D.biUnion id)) =
        value w X + value w Y := by
  obtain ⟨C,h⟩ := G.conformal_partition a b x y
  exact ⟨C,h,fun _ sub => (h.exchange sub).2.2.2.2.2.2⟩

-- Arbitrary prescribed families and arbitrary signed objectives.
example {n m : ℕ} (G : Graph n m) (T : Finset G.Page) (w : Vec m) :
    (Forest.Model.mk (Graph.vacuous n) T w).EvenExchange :=
  (G.initial_exchange T w).2.2

-- Two valuations can draw on the same capacities, including repeated slots.
open TriangleFree.Forest in
example {n m l k : ℕ} {β γ : Type} (G : Graph n m) (T : Finset G.Page) (w : Vec m)
    {O : Graph.Occupancy n β} {R : Graph.Occupancy n γ}
    (a : Tag.Encoding O l) (b : Tag.Encoding R k) :
    (Model.mk (Tag.stack O R) T w).Exchange :=
  ((Model.mk (Tag.stack O R) T w).encoded_exchange (a.stack b)).1

-- The two-vertex obstruction is excluded at every possible encoding size.
example (l : ℕ) : ¬Nonempty (Forest.Tag.Encoding Forest.Barrier.P.O l) :=
  Forest.Barrier.no_encoding l

-- No positive-degree or nonempty-family assumption on the initial graph.
example {n m : ℕ} (G : Graph n m) {M : Word m} {w : Vec m}
    (best : Best G.family w M) (covered : G.Covered M w) :
    ∃ T, G.PricedForest M w T := G.initial_forest best covered

-- A projected indecomposable pair has at most two signed slot changes.
example {n m : ℕ} (G : Graph n m) {M N : Word m} (hm : G.Feasible M)
    (hn : G.Feasible N) (ind : Indecomposable G.family M N) :
    ∃ p : Forest.Profile n, p.shift = G.degree M - G.degree N :=
  (G.indecomposable_degree hm hn ind).1.profile

-- Both inclusions hold at the smallest positive budget.
example {n m : ℕ} (G : Graph n m) {M : Word m} (hm : G.Feasible M) (y : Vec m) :
    (InCone G.family M y → G.cone M (G.profileSystem 1 M) y) ∧
    (G.cone M (G.profileSystem 1 M) y → G.cone M (G.system 1 M) y) :=
  ⟨G.profile_forward hm (by decide), G.profile_mono (by decide)⟩

-- The reverse direction still needs the normalized objective test.
example {n m : ℕ} (G : Graph n m) {M : Word m} (hm : G.Feasible M) :
    Exact G.family M (G.cone M (G.profileSystem 3 M)) ↔ G.ProfileTest 3 M :=
  G.profile_exact_iff hm (by decide)

example {n m : ℕ} (G : Graph n m) {M : Word m} (hm : G.Feasible M) :
    Exact G.family M (G.cone M (G.profileSystem (n+1) M)) :=
  G.profile_complete hm (by omega) (.inr (.inr (by omega)))

-- The tree hypothesis is exactly connectivity in the induced eligible graph.
open TriangleFree.Forest in
example {n m k : ℕ} {β : Type} [Fintype β] {G : Graph n m} {P : Model G β}
    (h : P.Ready) (p : Tag.Encoding P.O k) (U : Finset (Fin n))
    (conn : ∀ i ∈ U, ∀ j ∈ U, Relation.EqvGen (P.Within U) i j) :
    P.loss U = (∑ i ∈ U, P.z i) -
      ∑ e ∈ P.treeEdges U, P.rebate (G.edge e).1 (G.edge e).2 :=
  (h.connected_subtree p conn).1

-- Releasing two slots at the same vertex always meets the safe bound.
open TriangleFree.Forest in
example {n : ℕ} {A : Stage n} (h : A.Valued) (ready : A.model.Ready)
    {U : Finset (Fin n)} (t : A.model.Tree U) {i : Fin n} (hi : i ∈ U)
    {x} (hx : A.model.Valid (holes U i i) x) :
    A.model.extra U x i i ≤ 0 :=
  ((h.subtree ready t).2 i hi i hi).1 x hx (Model.GoodPair.self _ _ _)

-- Check the bound with the actual inserted path and all its lengths.
open TriangleFree.Forest in
example {n m : ℕ} {β : Type} [Fintype β] {G : Graph n m} {P : Model G β}
    {U V : Finset (Fin n)} {i j : Fin n} {W B L : ℚ} {x}
    (t : P.Tree U) (l : P.Laws) (ev : P.EvenExchange)
    (r : P.Route i j V W B L) (sub : V ⊆ U) (hx : P.Valid (holes U i j) x)
    (c : P.ClearPath V x) :
    P.pay x ≤ P.opt (del U) +
      (P.z i + P.z j - ∑ e ∈ P.treeEdges V, (P.q e + P.rebate (G.edge e).1 (G.edge e).2)) / 2 :=
  (t.pair_value l ev r sub hx).1 c

-- At a critical objective one prescribed family works for all subtrees and hits.
open TriangleFree.Forest in
example {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m} (h : G.Critical k M w) :
    ∃ T : Finset G.Page, T.Nonempty ∧ G.PricedForest M w T ∧
      ∀ U, (Model.mk (Graph.vacuous n) T w).Tree U → ∀ i ∈ U, ∀ j ∈ U,
        (Model.mk (Graph.vacuous n) T w).HitBound U i j := by
  obtain ⟨T,ne,f,s⟩ := h.subtrees
  exact ⟨T,ne,f,fun U t i hi j hj => ((s U t).2 i hi j hj).2⟩

-- Both adjusted gains draw on the same budget.
open TriangleFree.Forest in
example {n m : ℕ} {β : Type} [Fintype β] {G : Graph n m} {P : Model G β}
    {a b : Fin n} {d e : Fin m} {K L : G.Page}
    (l : P.Laws) (ev : P.EvenExchange) (ba : G.Links d b a)
    (strong : P.Strong d) (conn : Relation.EqvGen P.Adj a (G.edge e).1)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (ne : K ≠ L) (ek : e ∈ K.val) (el : e ∈ L.val) :
    P.pagePrice a b K + P.pagePrice a b L ≤ P.budget a b e :=
  l.adjusted_pair ev ba strong conn hk hl ne ek el

-- The central deduction holds even at a repeated terminal.
open TriangleFree.Forest in
example {n m : ℕ} {β : Type} [Fintype β] {G : Graph n m} {P : Model G β}
    {a b : Fin n} {d : Fin m} {U : Finset (Fin n)} {x}
    (tree : P.Tree U) (l : P.Laws) (ev : P.EvenExchange)
    (edge : G.Links d b a) (strong : P.Strong d) (ha : a ∈ U) (hb : b ∈ U)
    (hx : P.Valid (holes U a a) x) :
    P.extra U x a a ≤ -P.rebate a b :=
  tree.rebate_bound l ev edge strong hb (.point a) (Finset.singleton_subset_iff.mpr ha)
    (Finset.mem_singleton_self _) (by simp [edge.ne]) hx (Model.GoodPair.self _ _ _)

-- Keep the list of parity projections arbitrary.
open TriangleFree.Forest in
example {n m l : ℕ} (G : Graph n m) (f : Fin l → Fin n) (w : Vec m)
    (D : G.Page → ℚ) (η : Vec n) (pos : ∀ K, 0 ≤ D K) (nn : ∀ i, 0 ≤ η i)
    (L : List (ParitySite l)) :
    ∃ J : Word l → ℚ, Exchange ((G.terminalSet f).image (ParitySites.project L)) J ∧
      ∀ A X, G.Slots f A X → G.toll w D η X ≤ J (ParitySites.project L A) := by
  obtain ⟨J,ex,bound,_⟩ := G.toll_valuation f w D η pos nn L
  exact ⟨J,ex,bound⟩

-- The pairing covers all occurrences, including many at a single hub.
open TriangleFree.Forest in
example {n m : ℕ} {β ι : Type} [Fintype β] [DecidableEq ι] {G : Graph n m}
    {P : Model G β} {T : Finset (Fin n)} {A : Finset ι} {f : ι → Fin n} {x}
    (ev : P.EvenExchange) (fit : FitsTree T f A) (even : Even A.card)
    (hx : P.Valid (demand T f A) x) (miss : Blank (P.removed T) x.1) :
    ∃ C, Pairing A C := by
  obtain ⟨C,_,pairs,_⟩ := Model.argument_pairs ev fit even hx (P.removed_meets T) miss
  exact ⟨C,pairs⟩

-- The same plan bounds every input at any ready overlapping stage.
open TriangleFree.Forest in
example {n : ℕ} {A : Stage n} (h : A.Valued) (ready : A.model.Ready)
    (overlap : ¬ A.Separated) :
    ∃ S T a b d own, A.model.HubPlan S T a b d own ∧ A.model.BookBound T own a b d :=
  h.book_bound ready overlap

-- Apply the bound to any shared edge at a critical objective.
open TriangleFree.Forest in
example {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m} (h : G.Critical k M w) :
    ∃ T : Finset G.Page, T.Nonempty ∧ G.PricedForest M w T ∧
      let P := Model.mk (Graph.vacuous n) T w
      ∀ e, P.Shared e → ∃ U V a b d own, e ∈ P.treeEdges U ∧
        P.HubPlan U V a b d own ∧ P.BookBound V own a b d := by
  obtain ⟨T,ne,_,f⟩ := h.forest
  exact ⟨T,ne,f,f.book_bound⟩

-- Actual replacement, including an independently checkable encoding.
open TriangleFree.Forest in
example (n : ℕ) : Stage.CanReplace n := Stage.can_replace n

open TriangleFree.Forest in
example {n : ℕ} {A : Stage n} (h : A.Valued) (ready : A.model.Ready) :
    ∃ B : Stage n, B.Separated ∧ B.Valued ∧ B.model.Ready ∧
      B.model.opt 0 = A.model.opt 0 ∧ B.model.T.card ≤ A.model.T.card := by
  obtain ⟨B,_,_,p⟩ := Stage.books_finish h ready
  obtain ⟨bd,sep,val,b,_,_,eq⟩ := p.descend ready
  exact ⟨B,sep,val,b,eq,by omega⟩

-- Unconditional preservation of surviving edge identities and all ties.
open TriangleFree.Forest in
example {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m} (h : G.Critical k M w) :
    ∃ (B : Stage n) (edge : Fin B.edges → Fin m), Function.Injective edge ∧
      B.Separated ∧ B.model.w = w ∘ edge ∧ (∀ i, B.graph.edge i = G.edge (edge i)) ∧
      ∀ X ∈ ties G.family M w, ∃ y, B.model.Valid 0 y ∧
        B.model.pay y = value w M ∧ y.1 = X ∘ edge := by
  obtain ⟨_,B,_,rep,_,_,_,p,_,sep,_,_,_,_,_,_,tie⟩ := h.book_terminal
  obtain ⟨inj,same,price,_⟩ := p.coordinates
  exact ⟨B,rep.edge,inj,sep,price,same,tie⟩

section
open TriangleFree.Forest
open scoped Classical
variable {n m : ℕ} {β : Type} [Fintype β] {G : Graph n m} {P : Model G β}
  {a b : Fin n} {d e : Fin m} {S T : Finset (Fin n)} {own : Fin m → Fin n}
  (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
  {x : Word m × β} (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
  (he : e ∈ P.treeEdges T)

include R l ev in
example : ∃ r, Nonempty (Tag.Encoding (P.books T own a b) r) := R.encoding l ev

include R l ev hx px he in
example (on : x.1 e = true) : (P.routed T x.1 e).card ≤ 1 := R.present l ev hx px he on

include R l ev hx px he in
example (off : x.1 e = false) :
    P.fan T x.1 e (G.edge e).1 = P.fan T x.1 e (G.edge e).2 :=
  R.equal_fans l ev hx px he off (G.links_edge e)

include R l ev hx px he in
example (off : x.1 e = false) (pos : (P.routed T x.1 e).Nonempty) :
    (∑ K ∈ P.routed T x.1 e ∪ P.fan T x.1 e (G.edge e).1, P.pagePrice a b K) =
      P.budget a b e := (R.old_active l ev hx px he off pos).2

include R l ev hx px he in
example : ∃ J : P.Gate T own a b e (Model.projectAt G e),
    Exchange J.S J.F ∧ ∀ B, P.Labels T e x.1 B →
      J.F (ParitySites.project (Model.projectAt G e) B) = P.quoted T own a b e x.1 := by
  obtain ⟨J⟩ := R.gate l ev he (Model.projectAt G e)
  exact ⟨J,J.exchange,fun _ ref => (R.gate_equal l ev hx px he J ref).2⟩

end

-- This test retains the global comparison hypothesis explicitly.
example {n m k d : ℕ} {G : Graph n m} {M : Word m}
    (hm : G.Feasible M) (hk : 3 ≤ k) (budget : 3*d ≤ k) (data : G.ComparesBooks M k d budget) :
    G.ProfileTest k M := (Graph.exact_from_books hm hk data).2.1

open scoped Classical

-- Even a book at hubs of unbounded ambient degree uses this budget.
open TriangleFree.Graph TriangleFree.Query in
example {n m k : ℕ} (G : Graph n m) {M : Word m} {L : Law (Fin n) (Star m) k}
    (hm : G.Feasible M) (sound : Sound (G.starSpec (G.Screen M)) L)
    (u v : Fin n) (s z : Transcript n m) (small : z.card < k) (p : 0 < L.mass z)
    (rep : (G.chart M {u,v} ∅ 154).Reports s z) :
    G.Completed M {u,v} ∅ s z := by
  apply G.chart_complete hm sound small p _ rep
  have bd := Finset.card_insert_le u ({v} : Finset (Fin n))
  rw [Finset.card_singleton] at bd
  rw [Finset.card_empty]
  omega

open TriangleFree.Graph TriangleFree.Query in
example {n m k : ℕ} (G : Graph n m) {M : Word m} {L : Law (Fin n) (Star m) k}
    (hm : G.Feasible M) (sound : Sound (G.starSpec (G.Screen M)) L)
    (hk : 462 ≤ k) (e : Fin m) :
    (G.chart M ∅ {(G.edge e).2} 154).act (fun s => bit (reported s e) - bit (M e)) L.mass ∅ =
      gain (G.starSpec (G.Screen M)) M L.mass e :=
  G.chart_edge hm sound hk (by simp) e (.inr (by simp))

-- One pointwise construction would work unchanged at every larger budget.
example {n m k : ℕ} {G : Graph n m} {M : Word m}
    (hm : G.Feasible M) (hk : 462 ≤ k) (h : G.PointwiseBooks M) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) := h.exact hm hk

-- The network is fixed before a new matching or a local report is supplied.
section
open Graph Forest Forest.Stage Wiring
variable {n m k : ℕ} {G : Graph n m} {M : Word m} {w : Vec m}

example (crit : G.Critical k M w) :
    ∃ (g a : ℕ) (W : Dual.Wires g a) (S : Dual.Domain g a) (F : Dual.Table g a ℚ)
      (lift : ↥(ties G.family M w) → Dual.Assignment g a),
      Function.Injective lift ∧ (∀ X, Dual.Feasible W S X → Dual.eval X F ≤ value w M) ∧
        ∀ N, Dual.Feasible W S (lift N) ∧ Dual.eval (lift N) F = value w M := by
  obtain ⟨_,_,_,_,D,_,_,_,_,_,_,_,_,_,_,top,lift,inj,hit⟩ := crit.wired
  let P := D.complete G
  exact ⟨_,_,P.wires,P.domain,P.table,lift,inj,top,fun N => (hit N).2⟩

example {T : Finset G.Page} {B : Stage n} {r : ℕ}
    {rep : (Model.mk (vacuous n) T w).Replacement B.model}
    (f : G.PricedForest M w T) (hm : G.Feasible M) (p : BookPath (atGraph G w T) B r rep) :
    ∃ (D : Panel n) (Z : D.State) (L : D.Layout G w) (t : D.I → D.I → Transcript n m → ℚ),
      ∀ z, G.Admissible M z → value w (reported z) = value w M →
        ∃ Y : D.State, (D.complete G).Valid (D.reference G (reported z) Y) ∧
          ∀ i x, G.Completed M (L.B i) (L.C i) x z →
            L.bill t M i x = (D.cell i).F (Y i) - (D.cell i).F (Z i) := by
  obtain ⟨D,Z,L,h⟩ := f.wire hm p
  obtain ⟨t,_,paid⟩ := f.payment h
  refine ⟨D,Z,L,t,fun z hz tie => ?_⟩
  obtain ⟨Y,valid,_,eq,_⟩ := paid z hz
  exact ⟨Y,valid,fun i x read => (eq i x read).2 tie⟩

-- The two slots may start in either order. The turn placement comes first.
example {X Y : Word m} {z : Fin m → ℤ} {f : Fin m → Fin m} {A : Word 2}
    (h : LocalTurn X Y z f) (g : Finset (Fin m))
    (labels : (∑ j, (A j).toNat) = (LocalTurn.picked X ∩ g).card)
    (t : Fin m → ℕ) (pair : ∀ i ∈ g, X i ≠ Y i → f i ∈ g → t (f i) = t i) :
    ∃ (B : Word 2) (s : Fin 2 → ℕ), ∀ J : Finset ℕ,
      ∑ j, bit (blend A B s J j) = ∑ i ∈ g, bit (blend X Y t J i) := by
  obtain ⟨P,_,_,allTags⟩ := h.route labels
  obtain ⟨s,_,eq⟩ := allTags t pair
  exact ⟨P.nextWord,s,eq⟩

-- The remaining global routing requirement is explicit.
example (hm : G.Feasible M) (hk : 462 ≤ k) (routes : G.WiredBooks M) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) := routes.exact hm hk
end

-- Terminal payments and the residual conditions use the actual assembly.
section
open Graph Forest Forest.Stage Wiring
variable {n m k : ℕ} {G : Graph n m} {M : Word m}

example {A B : Stage n} {r : ℕ} {rep : A.model.Replacement B.model}
    {X : Word A.edges} {D : Panel n} {Z : D.State} {L : D.Layout A.graph A.model.w}
    {Y : (BookPath.terminal B).State} (F : Assembly.Copy A B rep D Z L Y)
    (R : A.graph.TurnRule X) (b : Assembly.Copy.Books D A.edges)
    (p : BookPath A B r rep) (hm : A.graph.Feasible X)
    (ref : Tile.Represents (separatedTile B.graph B.model.T B.model.w) (X ∘ rep.edge) Y)
    (prot : R.Protects (B.model.T.image rep.page)) (h : F.Reduced R b) :
    (F.install R b).Checked L X Z :=
  F.install_checked R b p hm ref prot h

-- The two equalities include partial matchings and vertices of unbounded degree.
example (hm : G.Feasible M) (hk : 462 ≤ k)
    (dis : ∀ P Q : G.Page, P ≠ Q → Disjoint P.val Q.val) :
    Exact G.family M (G.cone M (G.system k M)) ∧ G.ProfileTest k M ∧
      Exact G.family M (G.cone M (G.profileSystem k M)) :=
  exact_of_disjoint_pages hm hk dis

-- It suffices that some supporting family per objective is separated.
example (hm : G.Feasible M) (hk : 462 ≤ k)
    (pick : ∀ w, G.Critical k M w → ∃ T : Finset G.Page, T.Nonempty ∧
      (Model.mk (vacuous n) T w).Ready ∧ G.PricedForest M w T ∧ (atGraph G w T).Separated) :
    Exact G.family M (G.cone M (G.system k M)) := by
  apply And.left (exact_of_removed hm hk ?_)
  intro w h
  obtain ⟨T,ne,ready,f,sep⟩ := pick w h
  exact ⟨T,ne,ready,f,fun overlap => (overlap sep).elim⟩

example (bad : G.Violation k M) (hk : 462 ≤ k) :
    ∃ P Q : G.Page, P ≠ Q ∧ ∃ i ∈ P.val, i ∈ Q.val := by
  obtain ⟨_,h,all⟩ := bad.overlap hk
  obtain ⟨T,ne,ready,f⟩ := h.forest
  obtain ⟨P,_,Q,_,pair⟩ := (all T ne ready f).1
  exact ⟨P,Q,pair⟩
end

-- The matching result includes the unsaturated case and arbitrary signed weights.
example {n m k : ℕ} (G : Graph n m) (o : Oracle) (w : Vec m)
    (hk : 462 ≤ k) (h : o.Sound) :
    G.Feasible (G.matching o w k).1 ∧
      ∀ X, G.Feasible X → value w X ≤ value w (G.matching o w k).1 := by
  obtain ⟨feas,opt⟩ := (G.lp_reduction o w hk h).1.1
  exact ⟨(G.mem_family _).mp feas,fun X hx => opt X ((G.mem_family _).mpr hx)⟩

example {n m k : ℕ} (G : Graph n m) (o : Oracle) (w : Vec m)
    (hk : 462 ≤ k) (h : o.Sound) (missing : (G.factor o w k).1 = none) :
    ¬ ∃ X, G.Factor X := by
  have res := (G.lp_reduction o w hk h).2.1
  rw [missing] at res
  exact res
