-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DecodeBase

@[expose] public section

/-! At a real gate a path to a live output is recorded by its
top coordinate, its bottom site, and the condition on original
words that every output on the path be zero. -/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {m : ℕ}

abbrev GateTrack (m : ℕ) := Fin m → GateKey m → (Word m → Prop) → Prop

namespace GateTrack

def empty (m : ℕ) : GateTrack m := fun _ _ _ => False

def key (f : Word m → Word m) (s : ParitySite m) : GateKey m :=
  (fun U => f U s.i, fun U => s.project (f U) s.i)

def up (s : ParitySite m) (i : Fin m) :=
  if i = s.i ∨ i = s.j then s.i else i

def extend (s : ParitySite m) (p : GateKey m) (i : Fin m) (z : Word m → Prop) :=
  if i = s.i ∨ i = s.j then fun U => z U ∧ p.2 U = false else z

def push (t : GateTrack m) (s : ParitySite m) (p : GateKey m) : GateTrack m :=
  fun i q z =>
    (i = s.i ∧ q = p ∧ z = fun U => p.2 U = false) ∨
    ∃ j w, t j q w ∧ i = up s j ∧ z = extend s p j w

def Has (t : GateTrack m) (p : GateKey m) := ∃ i z, t i p z

def atSlot (t : GateTrack m) (i : Fin m) := ∃ p z, t i p z

def Refs (t : GateTrack m) (S : Finset (Word m)) (F : Word m → ℝ) :=
  ∀ i p z, t i p z → ∀ b : Bool, ∃ U, MaxWord S F U ∧ z U ∧ p.1 U = b

end GateTrack
end TriangleFree.Search.Position
