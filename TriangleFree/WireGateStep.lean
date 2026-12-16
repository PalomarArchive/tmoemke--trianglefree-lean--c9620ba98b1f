-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.WireGateRead
public import TriangleFree.WireSum

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b i : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {X : Word m}

namespace BookGates
variable (J : P.BookGates T own a b) {Y : Selection G}

variable {k : ℕ} {H : Graph n k}
    {edge : Fin k → Fin m} {page : H.Page → G.Page} {b₀ : β}

/-- Arbitrary panel words give actual occupancies, preserving both the
score and the exterior loads, with no hypothesis about an optimum. -/
theorem decode_use {A : J.panel.State} (ha : J.panel.Valid A) :
    ∃ y : {Y // P.Legal T Y}, (∀ i, J.panel.load A i = (P.books T own a b).load y i) ∧
      J.panel.score A = (P.books T own a b).score y ∧ J.Fits y.val A := by
  obtain ⟨Y,legal,h,eq,_⟩ := J.decode ha
  exact ⟨⟨Y,legal⟩,h.load,eq,h⟩

variable {J} {A : J.panel.State}

theorem Reads.cut_load (h : J.Reads X A) (C : G.Cut (P.removed T) H edge page) (i : Fin n) :
    J.panel.load A i + H.degree (X ∘ edge) i = G.degree X i := by
  rw [h.load,P.occupied_cast,C.degree,add_comm]

theorem Reads.advance (h : J.Reads X A)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (C : G.Cut (P.removed T) H edge page) (hx : P.Valid 0 (X,b₀))
    (px : P.pay (X,b₀) = P.opt 0) :
    J.panel.score A = (∑ e ∈ P.removed T, P.w e * bit (X e)) ∧
    ∃ y : {Y // P.Legal T Y}, J.Fits y.val A ∧
      (P.afterBooks T own a b edge page).Valid 0 (X ∘ edge,(b₀,y)) ∧
      (P.afterBooks T own a b edge page).pay (X ∘ edge,(b₀,y)) =
        (P.afterBooks T own a b edge page).opt 0 := by
  obtain ⟨y,load,score,fit⟩ := J.decode_use h.valid
  let Q := P.afterBooks T own a b edge page
  have valid : Q.Valid 0 (X ∘ edge,(b₀,y)) := by
    constructor
    · intro L hl
      exact (R.replace l ev C).avoids (x := (X,b₀)) hl
        (hx.1 _ ((R.replace l ev C).retained L hl))
    intro i
    change H.degree (X ∘ edge) i + (P.O.load b₀ i + (P.books T own a b).load y i) + 0 ≤ 2
    have le : G.degree X i + P.O.load b₀ i + 0 ≤ 2 := hx.2 i
    rw [← load i]
    linarith only [h.cut_load C i,le]
  have opt : Q.opt 0 = P.opt 0 := (R.replace l ev C).optimal
  have le := Q.pay_le valid
  rw [opt] at le
  have eq : Q.pay (X ∘ edge,(b₀,y)) =
      value (P.w ∘ edge) (X ∘ edge) + (P.O.score b₀ + J.panel.score A) := by
    rw [score]
    rfl
  change value P.w X + P.O.score b₀ = P.opt 0 at px
  rw [C.value] at px
  have exactScore := le_antisymm (show J.panel.score A ≤ ∑ e ∈ P.removed T, P.w e * bit (X e)
    by linarith only [px,le,eq]) h.score
  refine ⟨exactScore,y,fit,valid,?_⟩
  exact eq.trans (by rw [exactScore,← show P.opt 0 = Q.opt 0 from opt.symm]; linarith only [px])

end BookGates
end TriangleFree.Forest.Model
