-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.RuleMotion

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Wiring
open scoped Classical
variable {n m k : ℕ} {H : Graph n m} {G : Graph n k} {β : Type} [Fintype β]
    {P : Model H β} {T : Finset (Fin n)} {M : Word k}
    {x z : Transcript n k} {ι : Fin m → Fin k} {K : H.Page}
    {u v : Fin n} {U V : Finset (Fin n)} {e i j : Fin m}
    {D : Finset (Fin m)} {Q : H.StepRule ι M D} {R : G.TurnRule M}
    {E : Type} [DecidableEq E] {tag : Fin m → E}

/-- A label only has to preserve actual turns within the visible
pages of the book. Pairs on unrelated components are immaterial. -/
def Joined (P : Model H β) (e : Fin m) (ι : Fin m → Fin k) (R : G.TurnRule M)
    (x : Transcript n k) (tag : Fin m → E) : Prop :=
  ∀ K ∈ P.T, e ∈ K.val → (∀ i ∈ K.val, tint (M ∘ ι) (reported x ∘ ι) i = true) →
    ∀ v i j, i ∈ K.val → j ∈ K.val → AtSite H i v → AtSite H j v →
      Opposite (M ∘ ι) (reported x ∘ ι) i j →
      R.turns x v false (Fin.castAdd 2 (ι i)) = Fin.castAdd 2 (ι j) →
      tag i = tag j

omit [Fintype β] in
theorem Joined.respects (h : P.Joined e ι R x tag)
    (same : ∀ i, H.edge i = G.edge (ι i)) (hl : (H.edge e).1 ∈ U) (hr : (H.edge e).2 ∈ U)
    (held : Q.Held R) (hm : G.Feasible M)
    (read : G.Completed M U V x z) (ok : G.Admissible M z) (B : Finset E) :
    P.Respects (M ∘ ι) (reported x ∘ ι) e (ChartTurn G U V x Q)
      (blend (M ∘ ι) (reported x ∘ ι) tag B) := by
  constructor
  · intro i
    unfold blend
    split <;> simp
  intro K hk he vis v i j act hi hj
  obtain ⟨_,a,b,p,_⟩ := act.motion same hl hr he vis held hm read ok hi
  have eq := h K hk he vis v i j hi hj a b act.1 p
  by_cases hit : tag j ∈ B <;> simp [blend,eq,hit]

omit [Fintype β] in
theorem Joined.hybrid (h : P.Joined e ι R x tag)
    (same : ∀ i, H.edge i = G.edge (ι i)) (hl : (H.edge e).1 ∈ U) (hr : (H.edge e).2 ∈ U)
    (held : Q.Held R) (hm : G.Feasible M)
    (read : G.Completed M U V x z) (ok : G.Admissible M z) (B : Finset E)
    (room : P.LocalRoom T e (blend (M ∘ ι) (reported x ∘ ι) tag B)) :
    P.BookHybrid T (M ∘ ι) (reported x ∘ ι) e (ChartTurn G U V x Q)
      (blend (M ∘ ι) (reported x ∘ ι) tag B) :=
  ⟨h.respects same hl hr held hm read ok B, room⟩

end TriangleFree.Forest.Model
