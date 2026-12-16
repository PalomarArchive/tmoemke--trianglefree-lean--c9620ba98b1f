-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HitResult
public import TriangleFree.Start

@[expose] public section

namespace TriangleFree.Search
open TriangleFree.Dual

variable {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] {n m : ℕ}

def Link (S : Domain n m) (G : Table n m 𝕂) (A : Assignment n m) (p q : Port n m) :=
  p.1 = q.1 ∧ Turn (S p.1) (G p.1) (A p.1) p.2 q.2

variable {S : Domain n m} {G : Table n m 𝕂} {A : Assignment n m}
    {p q : Port n m}

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem Link.symm (e : Link S G A p q) : Link S G A q p := by
  obtain ⟨eq,t⟩ := e
  exact ⟨eq.symm, by rw [← eq]; exact turn_symm t⟩

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem Link.ne (e : Link S G A p q) : p ≠ q := by
  rintro rfl
  exact e.2.1 rfl

omit [Field 𝕂] [IsStrictOrderedRing 𝕂] in
theorem Link.connected (e : Link S G A p q) :
    Relation.EqvGen (Link S G A) p q :=
  .rel p q e

end TriangleFree.Search
