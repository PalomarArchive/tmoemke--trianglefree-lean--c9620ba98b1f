-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceCodeLoop
public import StrongFace.FaceCodeObserve
public import StrongFace.FaceCodeScan
public import StrongFace.FaceCodePivot
public import StrongFace.FaceCodeCost

/-!
# An executable, metered reduction in the array model

The code depends only on the dimension. The input family is accessible
by the optimizer port. The weights are accessible by the sign port.
Computing the address tables and implementing these ports are separate
from the instruction count. No oracle answer influences the upper bound.
-/
@[expose] public section
namespace StrongFace

variable {m : ℕ}

namespace Code

def parts (m : ℕ) : Parts m :=
  ⟨measure m, packed m, probeScan m, pivot m, cutProgram m, transformProgram m⟩

theorem implements_parts (O : Z m → Z m) (g : Z m → Bool) : Implements (parts m) O g :=
  ⟨eval_measure O g, eval_packed O g, eval_probeScan O g, eval_pivot O g,
    eval_cutProgram O g, eval_transformProgram O g⟩

def compiled (m : ℕ) : Code m Unit (Z m) := Loops.program (parts m)

theorem eval_compiled (O : Z m → Z m) (g : Z m → Bool) :
    eval O g (compiled m) () = exposeWith O g :=
  Loops.program_eval (implements_parts O g)

def sizeBound (m : ℕ) :=
  9 + m * (217 +
    (14 + m * (40*m + 84 + ((m+2)^2*(6*m+4)+1)*(46*m+51))) +
    2 * (m*22+1) +
    (m+1) * (2*m*(m*73+86)+1 + (131*m^2+22*m+17)) +
    (48*m^2+48*m+1) + (48*m^3+60*m^2+24*m+5) + 176*m + 61*m^2)

theorem size_compiled (m : ℕ) : (compiled m).size = sizeBound m := by
  rw [compiled, Loops.program_size]
  simp only [parts, size_measure, size_packed, size_probeScan, size_pivot,
    size_cutProgram, size_transformProgram, sizeBound]

def steps (m : ℕ) := sizeBound m * primitiveCost m

theorem meter_compiled (O : Z m → Z m) (g : Z m → Bool) :
    (meter O g (compiled m) ()).1 = exposeWith O g ∧
    (meter O g (compiled m) ()).2 ≤ steps m := by
  have h := eval_cost O g (compiled m) ()
  rwa [eval_compiled,size_compiled] at h

end Code

/-- An explicit range check at both external interfaces. Arbitrary
inputs to a port can now be serviced at the same polynomial cost. -/
def clip (z : Z m) : Z m :=
  fun i => min (2^exponent m) (max (-(2^exponent m)) (z i))

theorem clip_bdd (z : Z m) : Bdd (clip z) (2^exponent m) := by
  intro i
  have : (0:ℤ) ≤ 2^exponent m := by positivity
  rw [clip,abs_le]
  exact ⟨le_min (by omega) (le_max_left _ _), min_le_left _ _⟩

theorem clip_eq {z : Z m} (hz : Bdd z (2^exponent m)) : clip z = z := by
  funext i
  obtain ⟨l,u⟩ := abs_le.mp (hz i)
  rw [clip,max_eq_right l,min_eq_right u]

theorem Mixed.Safe.clipped {O : Z m → Z m} {g : Z m → Bool} {p : Mixed m} {q t : ℕ}
    (h : p.Safe O g (2^exponent m) q t) :
    p.run (O ∘ clip) (g ∘ clip) = p.run O g := by
  induction p generalizing q t with
  | done b => rfl
  | ask r k ih =>
    rw [Safe] at h
    rw [run,run,Function.comp_apply,clip_eq h.1]
    exact ih _ h.2.2
  | sign r k ih =>
    rw [Safe] at h
    rw [run,run,Function.comp_apply,clip_eq h.1]
    exact ih _ h.2.2
  | batch qs k ih =>
    rw [Safe] at h
    rw [run, run]
    have he : (fun j s => (O ∘ clip) (qs j s)) = (fun j s => O (qs j s)) := by
      funext j s
      rw [Function.comp_apply, clip_eq (h.1 j s)]
    rw [he]
    exact ih _ h.2.2

def reduceWith (O : Z m → Z m) (g : Z m → Bool) : Z m × ℕ :=
  Code.meter (O ∘ clip) (g ∘ clip) (Code.compiled m) ()

theorem reduction_cost (O : Z m → Z m) (g : Z m → Bool) :
    (reduceWith O g).2 ≤ Code.steps m :=
  (Code.meter_compiled _ _).2

theorem compiled_reduction (S : Set (Z m)) (O : Z m → Z m) (w : R m)
    (hs : Binary S) (ho : Correct S O) :
    let r := reduceWith O (signOracle w)
    r.1 = expose O w ∧ r.2 ≤ Code.steps m ∧ Bdd r.1 (2^exponent m) ∧
      face S r.1 = opt S w := by
  obtain ⟨safe,bd,hface⟩ := binary_reduction S O w hs ho
  have h : (reduceWith O (signOracle w)).1 = expose O w :=
    (Code.meter_compiled _ _).1.trans safe.clipped
  exact ⟨h,reduction_cost _ _,h.symm ▸ bd,by rw [h]; exact hface⟩

end StrongFace
