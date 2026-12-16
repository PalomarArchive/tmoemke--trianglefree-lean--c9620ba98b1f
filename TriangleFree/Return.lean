-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Link

@[expose] public section

/-! A collision joins two searches. Reverse the second path to get
a walk starting and ending at occurrences of the same disagreement.
The two occurrences need not be distinct. -/
namespace TriangleFree.Search

variable {P : Type*}

inductive Leg (mate : P → P) (ok : P → Prop) (R : P → P → Prop) :
    P → P → ℕ → Prop
  | last {p q} : R p q → Leg mate ok R p q 1
  | cons {p q t k} : R p q → ok q → Leg mate ok R (mate q) t k →
      Leg mate ok R p t (k+1)

namespace Leg
variable {mate : P → P} {ok : P → Prop} {R : P → P → Prop} {p q x y t : P} {k : ℕ}

theorem pos (h : Leg mate ok R p t k) : 0 < k := by
  cases h <;> omega

theorem snoc (h : Leg mate ok R p t k) (agree : ok t) (e : R (mate t) y) :
    Leg mate ok R p y (k+1) := by
  induction h with
  | last f => exact .cons f agree (.last e)
  | cons f a _ ih => exact .cons f a (ih agree e)

end Leg

namespace Network
variable {N : Network P} {p q x y t : P} {k : ℕ}

theorem Input.forward (h : N.Input p) (L : Leg N.mate N.ok N.edge p t k) :
    ∃ a l, N.Root a ∧ Leg N.mate N.ok N.edge a t l := by
  induction h generalizing k with
  | start r => exact ⟨_,_,r,L⟩
  | step _ e ok ih => exact ih (.cons e ok L)

theorem Input.backward (h : N.Input q) (L : Leg N.mate N.ok N.edge p q k) :
    ∃ b l, N.Root b ∧ Leg N.mate N.ok N.edge p b l := by
  induction h generalizing k with
  | start r => exact ⟨_,_,r,L⟩
  | @step a b _ e ok ih =>
    have step : N.edge (N.mate (N.mate b)) a := by rw [N.inv]; exact N.sym e
    exact ih (L.snoc ((N.paired b).mpr ok) step)

theorem Collision.return_walk (h : N.Collision) :
    ∃ p t k, ¬N.ok p ∧ (t = p ∨ t = N.mate p) ∧ N.Root p ∧
      Leg N.mate N.ok N.edge p t k := by
  obtain ⟨x,y,hx,hy,e⟩ := h
  obtain ⟨p,_,r,w⟩ := hx.forward (.last e)
  obtain ⟨t,k,s,l⟩ := hy.backward w
  refine ⟨p,t,k,r.bad,?_,r,l⟩
  rcases r with rfl | rfl
  · exact s
  rw [N.inv]
  exact Or.symm s

end Network
open TriangleFree.Dual

variable {n m : ℕ}

def aligned (W : Wires n m) (A : Assignment n m) (p : Port n m) :=
  A p.1 p.2 = A (W.rev p).1 (W.rev p).2

theorem aligned_mate (W : Wires n m) (A : Assignment n m) (p : Port n m) :
    aligned W A (W.rev p) ↔ aligned W A p := by
  unfold aligned
  rw [W.inv p,eq_comm]

def otherFaults (W : Wires n m) (A : Assignment n m) (p : Port n m) :=
  faults W A \ {p,W.rev p}

theorem otherFaults_mate (W : Wires n m) (A : Assignment n m) (p : Port n m) :
    otherFaults W A (W.rev p) = otherFaults W A p := by
  unfold otherFaults
  rw [W.inv p,Finset.pair_comm]

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]

/-- A return with specified target disagreements and a specified number of turns.
The first occurrence p is the only one at which a disagreement is allowed.
The assignment and the root can change when a shorter return is found. -/
def ReturnAt (W : Wires n m) (S : Domain n m) (G : Table n m 𝕂)
    (D : Finset (Port n m)) (k : ℕ) : Prop :=
  ∃ (A : Assignment n m) (p t : Port n m),
    (∀ v, MaxWord (S v) (G v) (A v)) ∧ ¬aligned W A p ∧ otherFaults W A p = D ∧
    (t = p ∨ t = W.rev p) ∧ Leg W.rev (aligned W A) (Link S G A) p t k

variable {W : Wires n m} {S : Domain n m} {G : Table n m 𝕂} {A : Assignment n m}
    {r : Port n m} {bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2}

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem shortest_return (top : ∀ v, MaxWord (S v) (G v) (A v))
    (collision : (network W S G A r bad).Collision) :
    ∃ k, ReturnAt W S G (otherFaults W A r) k ∧
      ∀ l, ReturnAt W S G (otherFaults W A r) l → k ≤ l := by
  classical
  obtain ⟨p,t,k,b,endpt,root,leg⟩ := collision.return_walk
  have eq : otherFaults W A p = otherFaults W A r := by
    change p = r ∨ p = W.rev r at root
    rcases root with rfl | rfl
    · rfl
    exact otherFaults_mate _ _ _
  have existsLeg : ∃ k, ReturnAt W S G (otherFaults W A r) k :=
    ⟨k,A,p,t,top,b,eq,endpt,leg⟩
  exact ⟨_,Nat.find_spec existsLeg,fun _ e => Nat.find_min' existsLeg e⟩

end TriangleFree.Search
