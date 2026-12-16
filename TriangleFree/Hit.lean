-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.Reach
public import TriangleFree.Augment

@[expose] public section

namespace TriangleFree.Search
open Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] {n m : ℕ}

def network (W : Wires n m) (S : Domain n m) (F : Table n m 𝕂) (A : Assignment n m)
    (r : Port n m) (bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2) : Network (Port n m) where
  mate := W.rev
  inv := W.inv
  edge p q := p.1 = q.1 ∧ Turn (S p.1) (F p.1) (A p.1) p.2 q.2
  sym := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ⟨e,turn⟩
    change a = b at e
    subst b
    exact ⟨rfl,turn_symm turn⟩
  ok p := A p.1 p.2 = A (W.rev p).1 (W.rev p).2
  paired p := by rw [W.inv p,eq_comm]
  root := r
  bad := bad

def slice (T : Finset (Port n m)) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => (v,i) ∈ T

@[simp] theorem mem_slice (T : Finset (Port n m)) (v : Fin n) (i : Fin m) :
    i ∈ slice T v ↔ (v,i) ∈ T := by simp [slice]

variable {W : Wires n m} {S : Domain n m} {F : Table n m 𝕂} {A : Assignment n m}
    {r : Port n m} {bad : A r.1 r.2 ≠ A (W.rev r).1 (W.rev r).2}

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem slice_ordered {T : Finset (Port n m)} (ord : (network W S F A r bad).Ordered T)
    (v : Fin n) : OrderedTurns (S v) (F v) (A v) (slice T v) := by
  induction ord with
  | nil => simpa [slice] using (OrderedTurns.nil (S := S v) (F := F v) (X := A v))
  | @cons p q U hp hq e no _ ih =>
    obtain ⟨a,i⟩ := p
    obtain ⟨b,j⟩ := q
    obtain ⟨eq,turn⟩ := e
    change a = b at eq
    subst b
    by_cases h : v = a
    · subst v
      rw [show slice (insert (a,i) (insert (a,j) U)) a =
        insert i (insert j (slice U a)) by ext; simp]
      exact .cons i j (by simpa using hp) (by simpa using hq) turn
        (fun k hk other => no (a,k) ((mem_slice U a k).mp hk) ⟨rfl,other⟩) ih
    rw [show slice (insert (a,i) (insert (a,j) U)) v = slice U v by ext; simp [h]]
    exact ih

end TriangleFree.Search
