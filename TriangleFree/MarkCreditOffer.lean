-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkCreditFloor
public import TriangleFree.WireTreeLinear
public import TriangleFree.WireTriBlend

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X M N : Word m} {x : Word m × β}
    {K : G.Page}

/-- A fixed affine lower estimate for the nonlinear book term. The same
estimate works on every tested hybrid. The endpoint only needs to cover
the requested amount, including any external transfers. -/
def Offer (P : Model G β) (T : Finset (Fin n)) (a b : Fin n) (e : Fin m)
    (M N : Word m) (amount : ℚ) (test : Word m → Prop) : Prop :=
  ∃ (c : ℚ) (F : Word m → ℚ), WordLinear F ∧
    P.credit T a b e M = c + F M ∧ amount ≤ c + F N ∧
    ∀ X, test X → P.Room T e X → c + F X ≤ P.credit T a b e X

noncomputable def bookBase (P : Model G β) (T : Finset (Fin n))
    (own : Fin m → Fin n) (a b : Fin n) (e : Fin m) (X : Word m) : ℚ :=
  P.oldSpokes T own X e - P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e))

theorem bookBase_linear (l : P.Laws) :
    WordLinear (P.bookBase T own a b e) :=
  (P.oldSpokes_linear T own e).sub (WordLinear.scale (P.budget a b e / 2)
    ((P.routed_linear T l e).sub (WordLinear.bitAt e)))

variable {amount : ℚ} {test : Word m → Prop}

/-- Unconditional accounting for every tested word with room. The
coefficients are fixed before any grouping of changes or trails. -/
theorem Offer.weights (offer : P.Offer T a b e M N amount test) (l : P.Laws)
    (own : Fin m → Fin n) :
    ∃ w : Vec m,
      P.bookBase T own a b e N + amount - P.quoted T own a b e M ≤ value w N - value w M ∧
      ∀ X, test X → P.Room T e X →
        value w X - value w M ≤ P.quoted T own a b e X - P.quoted T own a b e M := by
  obtain ⟨c,F,lin,old,pay,hyb⟩ := offer
  let L := P.bookBase T own a b e
  have eq : WordLinear (fun X => L X + F X) := (bookBase_linear l).add lin
  refine ⟨fun i => L (Graph.single i) + F (Graph.single i),?_,?_⟩
  · rw [eq N,eq M]
    change L N + amount - (L M + P.credit T a b e M) ≤ _
    linarith only [old,pay]
  intro X hx room
  rw [eq X,eq M]
  change _ ≤ (L X + P.credit T a b e X) - (L M + P.credit T a b e M)
  linarith only [old,hyb X hx room]

variable {E : Type} [DecidableEq E]

theorem Offer.additive (offer : P.Offer T a b e M N amount test) (l : P.Laws)
    (own : Fin m → Fin n) (t : Fin m → E) (I : Finset E)
    (cover : ∀ i, M i ≠ N i → t i ∈ I) :
    ∃ cost : E → ℚ,
      P.bookBase T own a b e N + amount - P.quoted T own a b e M ≤ ∑ j ∈ I, cost j ∧
      ∀ A : Finset E, test (Wiring.blend M N t A) → P.Room T e (Wiring.blend M N t A) →
        (∑ j ∈ A, cost j) ≤ P.quoted T own a b e (Wiring.blend M N t A) -
          P.quoted T own a b e M := by
  obtain ⟨w,total,pay⟩ := offer.weights l own
  have all : Wiring.blend M N t I = N := by
    funext i
    by_cases h : M i = N i
    · simp [Wiring.blend,h]
    exact ite_eq_left (cover i h)
  refine ⟨fun j => value w (Wiring.blend M N t {j}) - value w M,?_,?_⟩
  · rw [← Wiring.blend_value,all]
    exact total
  intro A h room
  rw [← Wiring.blend_value]
  exact pay _ h room

end TriangleFree.Forest.Model
