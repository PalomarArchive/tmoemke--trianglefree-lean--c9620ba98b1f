-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.LiveRecoverTail

@[expose] public section

/-!
A real visit is named by its first child and output as functions of
the original gate word. This naming is independent of the order of
local price motions and of the assignment in the terminal fiber.
-/
namespace TriangleFree.Search.Position
open TriangleFree.Dual

variable {n m k : ℕ} {W : Wires n m} {D : Domain n m} {K : Table n m ℝ}

abbrev GateKey (m : ℕ) := (Word m → Bool) × (Word m → Bool)

def gateKey (X Y : Position W D K) (v : Fin n) (s : ParitySite m) : GateKey m :=
  (fun B => X.B.f v B s.i, fun B => Y.B.f v B s.i)

def GateSame (L : Finset (GateKey m)) (A B : Word m) : Prop :=
  ∀ p ∈ L, p.1 A = p.1 B ∧ p.2 A = p.2 B

def GateExposure (Z : Position W D K) (v : Fin n) (π : Finset (GateKey m)) : Prop :=
  ∃ witness : Finset (GateKey m) → Word m → Prop,
    (∀ A, MaxWord (D v) (Z.paid v) A → witness ∅ A) ∧
    (∀ L A B, witness L A → MaxWord (D v) (Z.paid v) B →
      Z.B.f v B = Z.B.f v A → GateSame L A B → witness L B) ∧
    ∀ L A, witness L A → MaxWord (D v) (Z.paid v) A → (∃ p ∈ π, p ∉ L) →
      ∃ E, L ⊂ E ∧ witness E A ∧ ∀ i ∈ E, i ∉ L → i.2 A = false →
        (∀ j ∈ E, j ∉ L → j.2 A = false → j = i) ∧
        ∃ B, witness E B ∧ MaxWord (D v) (Z.paid v) B ∧ Z.B.f v B = Z.B.f v A ∧
          GateSame L A B ∧ i.1 A ≠ i.1 B

inductive GateStack (P : Position W D K) (π : Fin n → Finset (GateKey m)) :
    Position W D K → Prop
  | start : GateStack P π P
  | move {p A c} {X : Position W D K} (prev : GateStack P π X)
      (act : Active X.L X.S X.G p A c) : GateStack P π (X.refresh act)
  | push {i} {X Y : Position W D K} {T : X.L.Round i} {r}
      (prev : GateStack P π X) (step : X.Step T Y r)
      (keys : ∀ v, ∀ s ∈ T.sites X.A v, X.gateKey Y v s ∈ π v) : GateStack P π Y

namespace GateStack
variable {P X Y : Position W D K} {π ρ : Fin n → Finset (GateKey m)}

theorem mono (path : P.GateStack π X) (sub : ∀ v, π v ⊆ ρ v) : P.GateStack ρ X := by
  induction path with
  | start => exact .start
  | move _ act ih => exact .move ih act
  | push _ step keys ih => exact .push ih step (fun v s hs => sub v (keys v s hs))

theorem append (path : P.GateStack π X) (tail : X.GateStack π Y) : P.GateStack π Y := by
  induction tail with
  | start => exact path
  | move _ act ih => exact .move ih act
  | push _ step keys ih => exact .push ih step keys

theorem stack (path : P.GateStack π X) : ∃ i, P.Stack X i := by
  induction path with
  | start => exact ⟨0,.start⟩
  | move _ act ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨i,.move h act⟩
  | push _ step _ ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨i+1,.push h step⟩

theorem trace {i} (path : P.GateStack π X) (tr : X.Trace Y i) : P.GateStack π Y := by
  obtain ⟨_,act,rfl⟩ := tr.as_refresh
  exact .move path act

end GateStack
end TriangleFree.Search.Position
