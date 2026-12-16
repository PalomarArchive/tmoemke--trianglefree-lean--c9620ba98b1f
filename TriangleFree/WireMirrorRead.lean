-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireEnd

@[expose] public section

/-! Reading the first pin of every mirror edge recovers all original
bits on every reference lift. This holds irrespective of the selected
first-copy realization and before testing feasibility. -/
namespace TriangleFree.Wiring.Panel
variable {n m : ℕ} (D : Panel n) (G : Graph n m)

noncomputable def mirrorPin (e : Fin m) : (D.complete G).Pin :=
  ⟨.inl (.inr (.inl e)), (0 : Fin 2)⟩

noncomputable def readMirror (Y : (D.complete G).State) : Word m :=
  fun e => (D.complete G).pinBit Y (D.mirrorPin G e)

noncomputable def readCompiled
    (A : Dual.Assignment (D.complete G).gates (D.complete G).arity) : Word m :=
  fun e =>
    let p := (D.complete G).port (D.mirrorPin G e)
    A p.1 p.2

theorem readMirror_reference (M : Word m) (Z : D.State) :
    D.readMirror G (D.reference G M Z) = M := rfl

theorem readMirror_decode (A : Dual.Assignment (D.complete G).gates (D.complete G).arity) :
    D.readMirror G ((D.complete G).decode A) = D.readCompiled G A := rfl

theorem readCompiled_encode (Y : (D.complete G).State) :
    D.readCompiled G ((D.complete G).encode Y) = D.readMirror G Y :=
  funext fun e => (D.complete G).encode_port Y (D.mirrorPin G e)

theorem readCompiled_reference (M : Word m) (Z : D.State) :
    D.readCompiled G ((D.complete G).encode (D.reference G M Z)) = M :=
  D.readCompiled_encode G _

theorem distinct_references {M N : Word m} (ne : M ≠ N) (Z U : D.State) :
    (D.complete G).encode (D.reference G M Z) ≠ (D.complete G).encode (D.reference G N U) := by
  intro eq
  have same := congrArg (D.readCompiled G) eq
  rw [D.readCompiled_reference,D.readCompiled_reference] at same
  exact ne same

theorem mirrorPin_injective : Function.Injective (D.mirrorPin G) := by
  intro e f eq
  have h : (Sum.inl (.inr (.inl e)) : (D.complete G).I) = .inl (.inr (.inl f)) :=
    congrArg Sigma.fst eq
  exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))

theorem mirrorPort_injective :
    Function.Injective (fun e => (D.complete G).port (D.mirrorPin G e)) :=
  (D.complete G).port_injective.comp (D.mirrorPin_injective G)

end TriangleFree.Wiring.Panel
