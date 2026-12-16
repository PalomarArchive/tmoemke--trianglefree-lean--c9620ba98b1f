-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.StarExchange
public import TriangleFree.SignDegree

@[expose] public section

/-! The ordinary gates are the two copies of each vertex. Wires join
corresponding positions of incident stars. Unused positions are frozen. -/
namespace TriangleFree.Graph.Ordinary
open TriangleFree.Dual DoubleWord
open scoped Classical
variable {n m : ℕ} (G : Graph n m)

abbrev gates (n : ℕ) := Fintype.card (DSite n)
noncomputable abbrev site (n : ℕ) := Fintype.equivFin (DSite n)

def other (x : DSite n) : Fin (m+2) → DSite n :=
  Fin.append (fun i => (x.1, Equiv.swap (G.edge i).1 (G.edge i).2 x.2))
    (fun _ : Fin 2 => (!x.1,x.2))

theorem other_twice (x : DSite n) (i : Fin (m+2)) :
    other G (other G x i) i = x := by
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i <;> simp [other]

noncomputable def wires : Wires (gates n) (m+2) where
  rev p := (site n (other G ((site n).symm p.1) p.2), p.2)
  inv := by
    rintro ⟨v,i⟩
    simp [other_twice]

def permits (x : DSite n) (i : Fin (m+2)) := other G x i ≠ x

theorem permits_ordinary (x : DSite n) (i : Fin m) :
    permits G x (Fin.castAdd 2 i) ↔ (G.edge i).1 = x.2 ∨ (G.edge i).2 = x.2 := by
  have ne := (G.ordered i).ne
  rcases x with ⟨b,x⟩
  simp only [permits,other,Fin.append_left]
  by_cases a : (G.edge i).1 = x
  · rw [← a]
    simp [ne.symm]
  by_cases b : (G.edge i).2 = x
  · rw [← b]
    simp [ne]
  simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm a) (Ne.symm b),a,b]

theorem permits_slack (x : DSite n) (t : Fin 2) :
    permits G x (Fin.natAdd m t) := by
  rcases x with ⟨b,v⟩
  cases b <;> simp [permits,other]

noncomputable def domain : Domain (gates n) (m+2) :=
  fun p => Finset.univ.filter (TwoBits (permits G ((site n).symm p)))

theorem mem_domain (p : Fin (gates n)) (X : Word (m+2)) :
    X ∈ domain G p ↔ TwoBits (permits G ((site n).symm p)) X := by
  simp [domain]

noncomputable def assign (B : DoubleWord n m) : Assignment (gates n) (m+2) :=
  fun p => G.slots B ((site n).symm p).1 ((site n).symm p).2

theorem assign_mem {B : DoubleWord n m} (hB : G.DoubleFeasible B) (p : Fin (gates n)) :
    assign G B p ∈ domain G p := by
  rw [mem_domain]
  constructor
  · intro j
    refine Fin.addCases (fun i => ?_) (fun t _ => permits_slack G _ t) j
    rw [permits_ordinary]
    simp only [assign, slots_ordinary, decide_eq_true_eq, mem_starEdges]
    exact And.left
  · have eq (b : Bool) : bit b = b.toNat := by cases b <;> simp [bit]
    simp only [assign,eq,← Nat.cast_sum, G.slots_count hB, Nat.cast_ofNat]

theorem slots_agree (B : DoubleWord n m) (x : DSite n) (i : Fin (m+2)) :
    G.slots B x.1 x.2 i = G.slots B (other G x i).1 (other G x i).2 i := by
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · simp only [other, Fin.append_left]
    by_cases h : x.2 = (G.edge j).1
    · simp [h]
    by_cases g : x.2 = (G.edge j).2
    · simp [g]
    rw [Equiv.swap_apply_of_ne_of_ne h g]
  · simp [other]

theorem assign_feasible {B : DoubleWord n m} (hB : G.DoubleFeasible B) :
    Dual.Feasible (wires G) (domain G) (assign G B) := by
  refine ⟨assign_mem G hB, ?_⟩
  rintro ⟨p,i⟩
  simp only [wires,assign,Equiv.symm_apply_apply]
  exact slots_agree G B _ _

end TriangleFree.Graph.Ordinary
