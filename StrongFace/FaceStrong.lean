-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceCodeMain
public import StrongFace.FaceRational

/-!
# Metered real optimization on a finite simple graph

The interpreter counts the discrete controller's array and integer
instructions. Both ports have a uniform cost bound for *every* argument
because prices and forms are clipped before use. Clipping leaves the
result unchanged. The fixed bit machine supplies the optimization port.
The addition machine supplies the other port. Input and output formatting,
preparing dimension constants, and the bit analysis of ordinary integer
operations are discussed in the accompanying proof.
-/
@[expose] public section
namespace StrongFace

variable {n m : ℕ}

def solveWith (e : Fin m → Fin n × Fin n) (mode : Bool)
    (g : Z m → Bool) : List Bool × ℕ :=
  if mode = true ∧ Graph.call e mode (clip 0) = [false] then ([false],1)
  else
    let r := reduceWith (Graph.oracle e mode) g
    (Graph.call e mode (clip r.1), r.2 + 2)

theorem solve_cost (e : Fin m → Fin n × Fin n) (mode : Bool) (g : Z m → Bool) :
    (solveWith e mode g).2 ≤ Code.steps m + 2 := by
  rw [solveWith]
  split
  · exact Nat.le_add_left_of_le (by decide)
  · exact Nat.add_le_add_right (reduction_cost _ _) _

theorem solve_correct (e : Fin m → Fin n × Fin n)
    (ho : ∀ i, (e i).1 < (e i).2) (hs : Function.Injective e)
    (mode : Bool) (w : R m) :
    (solveWith e mode (signOracle w)).1 = optimize e mode w := by
  have hz : clip (0 : Z m) = 0 := clip_eq (fun _ => by simp)
  rw [solveWith, hz, optimize, optimizeWith]
  split
  · rfl
  · rename_i h
    have hn := not_not.mp (mt (Graph.zero_failure_iff e ho hs mode).mpr h)
    obtain ⟨eq,_,bound,_⟩ := compiled_reduction _ _ w (Graph.binary e mode)
      (Graph.oracle_correct e ho hs mode hn)
    dsimp only
    rw [clip_eq bound,eq]
    rfl

theorem solve_rational (e : Fin m → Fin n × Fin n)
    (ho : ∀ i, (e i).1 < (e i).2) (hs : Function.Injective e)
    (mode : Bool) (w : TriangleFree.Vec m) :
    (solveWith e mode (rationalSign w)).1 =
      optimize e mode (fun i => (w i : ℝ)) := by
  rw [rationalSign_eq, solve_correct e ho hs]

/-- Every sign port invocation on rational data admits short register
encodings at every instruction, including inputs outside the promised range. -/
theorem clipped_registers (w : TriangleFree.Vec m) (z : Z m)
    {p q : List (AddMachine.Op m)} (hp : AddMachine.program (clip z) = p ++ q) :
    let D := TriangleFree.commonDen w
    let L := exponent m + TriangleFree.weightBits w
    0 < D ∧ D ≤ 2 ^ TriangleFree.weightBits w ∧
    ∃ a b : ℤ, |a| < 2 ^ L ∧ |b| < 2 ^ L ∧
      TriangleFree.ratBits ((a : ℚ) / D) ≤ 1 + 2*(L+1) ∧
      TriangleFree.ratBits ((b : ℚ) / D) ≤ 1 + 2*(L+1) ∧
      AddMachine.exec w (0,0) p = ((a : ℚ) / D, (b : ℚ) / D) := by
  obtain ⟨x,y,hx,hy,hr⟩ := AddMachine.prefix_bound (clip_bdd z) (by positivity)
    (fun i => (w i : ℝ)) hp
  obtain ⟨hd,hb,ax,ex,bx⟩ := val_rational w hx
  obtain ⟨_,_,ay,ey,by'⟩ := val_rational w hy
  rw [ex,ey] at hr
  refine ⟨hd,hb,registerNum w x,registerNum w y,ax,ay,bx,by',?_⟩
  have h := (AddMachine.exec_cast_zero w p).trans hr
  apply Prod.ext
  · have u := congrArg Prod.fst h
    simp only [AddMachine.castPair] at u
    exact_mod_cast u
  · have u := congrArg Prod.snd h
    simp only [AddMachine.castPair] at u
    exact_mod_cast u

/-- A common allowance for one controller step, including an external
call when present. It pays for a range check, a fresh register pair,
the sign program and the worst-case time of the fixed bit machine.
A step never needs both external calls. -/
def allowance (n m C D : ℕ) :=
  1 + (4*m+1) + (2 + m * (2*exponent m+4) + 1) +
    C * (n + m + m * (exponent m + 3) + 1)^D

def totalAllowance (n m C D : ℕ) :=
  (Code.steps m + 2) * allowance n m C D

/-- The arithmetic controller and both of its ports. Integer division
in the pivot circuit is exact on the valid execution. The bit machine
in this theorem implements the price port. The controller is an array
program and the sign port is a two-register additive real program. -/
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
  obtain ⟨k,c,d,Q,hq,tm,run⟩ := graph_machine
  refine ⟨k,c,d,Q,hq,tm,?_⟩
  intro n m e ho hs mode w
  have hc := solve_cost e mode (fun z => (evalSign w z).1)
  refine ⟨?_,hc,fun z => ⟨clip_bdd z,evalSign_steps w (clip_bdd z),
    run e ho hs mode _ (clip_bdd z)⟩, Nat.mul_le_mul_right _ hc⟩
  rw [funext (evalSign_spec w), solve_correct e ho hs]
  exact Graph.answer_spec e ho hs expose expose_spec mode w

end StrongFace
