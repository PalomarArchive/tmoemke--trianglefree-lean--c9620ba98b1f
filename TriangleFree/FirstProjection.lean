-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CycleOdd
public import TriangleFree.DualRows
public import TriangleFree.TurnsProject

@[expose] public section

/-!
Project the visits of a trace at each gate. The first coordinate of
each pair records the change in parity, the second is retired. The trace
may revisit a gate, but never uses the same coordinate twice.
-/
namespace TriangleFree.CycleOdd.Trace
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} (C : Trace W.rev k) (A : Assignment n m)
  (same : ∀ i, (C.left i).1 = (C.right i).1)

def firstSite (i : Fin k) : ParitySite m where
  i := (C.left i).2
  j := (C.right i).2
  distinct e := C.separate i i (Prod.ext (same i) e)
  reference := xor (A (C.left i).1 (C.left i).2) (A (C.right i).1 (C.right i).2)

def firstSites (v : Fin n) : List (ParitySite m) :=
  ((List.finRange k).filter fun i => (C.left i).1 == v).map (C.firstSite A same)

theorem mem_firstSites {v : Fin n} {s : ParitySite m} :
    s ∈ C.firstSites A same v ↔ ∃ i, (C.left i).1 = v ∧ C.firstSite A same i = s := by
  simp [firstSites]

theorem firstSites_pairwise (v : Fin n) :
    (C.firstSites A same v).Pairwise ParitySite.Apart := by
  unfold firstSites
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _
    (List.nodup_iff_pairwise_ne.mp ((List.nodup_finRange k).filter _))
  intro i j hi hj hne
  simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hi hj
  have gates := hi.trans hj.symm
  refine ⟨fun e => hne (C.left_inj (Prod.ext gates e)),
    fun e => C.separate i j (Prod.ext (gates.trans (same j)) e),
    fun e => C.separate j i (Prod.ext (gates.symm.trans (same i)) e.symm),
    fun e => hne (C.right_inj (Prod.ext ((same i).symm.trans (gates.trans (same j))) e))⟩

def firstProj (v : Fin n) : Word m → Word m :=
  ParitySites.project (C.firstSites A same v)

def firstProject (B : Assignment n m) : Assignment n m :=
  fun v => C.firstProj A same v (B v)

theorem first_simultaneous (X : Word m) (i : Fin k) :
    C.firstProj A same (C.left i).1 X (C.left i).2 =
      xor (xor (A (C.left i).1 (C.left i).2) (A (C.right i).1 (C.right i).2))
        (xor (X (C.left i).2) (X (C.right i).2)) ∧
    C.firstProj A same (C.left i).1 X (C.right i).2 = false :=
  ParitySites.simultaneous (C.firstSites_pairwise A same _) X (C.firstSite A same i)
    ((C.mem_firstSites A same).mpr ⟨i,rfl,rfl⟩)

theorem first_project_mark (B : Assignment n m) (i : Fin k) :
    C.firstProject A same B (C.left i).1 (C.left i).2 =
      xor (xor (A (C.left i).1 (C.left i).2) (A (C.right i).1 (C.right i).2))
        (xor (B (C.left i).1 (C.left i).2) (B (C.right i).1 (C.right i).2)) := by
  rw [firstProject, (C.first_simultaneous A same _ i).1, same i]

theorem first_project_erased (B : Assignment n m) (i : Fin k) :
    C.firstProject A same B (C.right i).1 (C.right i).2 = false := by
  rw [← same i]
  exact (C.first_simultaneous A same _ i).2

theorem first_project_outside (B : Assignment n m) (p : Port n m)
    (h : ∀ i, p ≠ C.left i ∧ p ≠ C.right i) :
    C.firstProject A same B p.1 p.2 = B p.1 p.2 := by
  apply ParitySites.outside
  intro s hs
  obtain ⟨i,hi,rfl⟩ := (C.mem_firstSites A same).mp hs
  exact ⟨fun e => (h i).1 (Prod.ext hi.symm e),
    fun e => (h i).2 (Prod.ext (hi.symm.trans (same i)) e)⟩

theorem first_mark_zero (i : Fin k) :
    C.firstProject A same A (C.left i).1 (C.left i).2 = false := by
  rw [C.first_project_mark A same A i, Bool.xor_self]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def firstDomain (S : Domain n m) : Domain n m :=
  fun v => (S v).image (C.firstProj A same v)

noncomputable def firstScore (S : Domain n m) (F : Table n m K) : Table n m K :=
  fun v => ParitySites.score (C.firstSites A same v) (S v) (F v)

omit [IsStrictOrderedRing K] in
theorem first_fiber (S : Domain n m) (F : Table n m K) (v : Fin n) :
    FiberMax (S v) (F v) (C.firstProj A same v) (C.firstScore A same S F v) :=
  ParitySites.fiber _ _ _

variable {S : Domain n m} {F : Table n m K}

theorem first_exchange (h : ∀ v, Exchange (S v) (F v)) (v : Fin n) :
    Exchange (C.firstDomain A same S v) (C.firstScore A same S F v) :=
  ParitySites.exchange _ (h v)

omit [IsStrictOrderedRing K] in
theorem first_tight (ha : ∀ v, MaxWord (S v) (F v) (A v)) (v : Fin n) :
    MaxWord (C.firstDomain A same S v) (C.firstScore A same S F v)
      (C.firstProject A same A v) ∧
    C.firstScore A same S F v (C.firstProject A same A v) = F v (A v) :=
  (C.first_fiber A same S F v).tight (ha v)

/-- Every visit is an actual tight turn at the reference. Consequently
no projected path joins different components of the original turn graph. -/
theorem first_no_merge (h : ∀ v, Exchange (S v) (F v))
    (ha : ∀ v, MaxWord (S v) (F v) (A v))
    (ht : ∀ i, Turn (S (C.left i).1) (F (C.left i).1) (A (C.left i).1)
      (C.left i).2 (C.right i).2)
    (v : Fin n) {a b : Fin m}
    (path : TurnComponent (C.firstDomain A same S v) (C.firstScore A same S F v)
      (C.firstProject A same A v) a b) :
    TurnComponent (S v) (F v) (A v) a b := by
  refine ParitySites.no_merge (L := C.firstSites A same v) (h v) (ha v) ?_ path
  intro s hs
  obtain ⟨i,rfl,rfl⟩ := (C.mem_firstSites A same).mp hs
  exact Relation.EqvGen.rel _ _ (ht i)

end TriangleFree.CycleOdd.Trace
