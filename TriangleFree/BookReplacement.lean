-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardTheorem
public import TriangleFree.BookResidual
public import TriangleFree.BookOutput

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {k : ℕ} {H : Graph n k} {edge : Fin k → Fin m} {page : H.Page → G.Page}

/-- Delete the tree and its pages, preserving the old occupancy and
adding all the new books with their joint hub constraints. -/
noncomputable def afterBooks (P : Model G β) (T : Finset (Fin n)) (own : Fin m → Fin n)
    (a b : Fin n) (edge : Fin k → Fin m) (page : H.Page → G.Page) :
    Model H (β × {Y : Selection G // P.Legal T Y}) :=
  ⟨Tag.stack P.O (P.books T own a b),P.residual page,P.w ∘ edge⟩

noncomputable def HubPlan.replace (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (C : G.Cut (P.removed T) H edge page) :
    P.Replacement (P.afterBooks T own a b edge page) where
  edge := edge
  page := page
  retained L h := (P.residual_mem page L).mp h
  distinct _ _ _ _ eq := C.distinct eq
  edges L _ := C.edges L
  represent x adm drop := by
    obtain ⟨X,r⟩ := x
    have cap (i) : G.degree X i ≤ 2 := by
      have h : G.degree X i + P.O.load r i + 0 ≤ 2 := adm i
      linarith only [h,P.O.nonneg r i]
    obtain ⟨Y,leg,loads,score⟩ := R.represent l ev cap (P.residual_avoid C X drop)
    refine ⟨(r,⟨Y,leg⟩),?_,?_⟩
    · intro i
      change H.degree (X ∘ edge) i + (P.O.load r i + (P.bookLoad T Y i : ℚ)) =
        G.degree X i + P.O.load r i
      rw [loads,P.occupied_cast,C.degree]
      ac_rfl
    · change value P.w X + P.O.score r ≤
        value (P.w ∘ edge) (X ∘ edge) + (P.O.score r + P.bookScore T own a b Y)
      rw [C.value]
      linarith only [score]
  bound y hy := by
    obtain ⟨Z,r,Y,leg⟩ := y
    obtain ⟨X,rfl,miss⟩ := C.extend Z
    have zero (w : Vec m) : ∑ e ∈ P.removed T, w e * bit (X e) = 0 :=
      sum_eq_zero fun e he => by simp [miss _ he,bit]
    have valid : P.Valid (fun i => (P.bookLoad T Y i : ℚ)) (X,r) := by
      refine ⟨P.residual_extend C X miss hy.1,?_⟩
      intro i
      change G.degree X i + P.O.load r i + (P.bookLoad T Y i : ℚ) ≤ 2
      have bound : H.degree (X ∘ edge) i + (P.O.load r i + (P.bookLoad T Y i : ℚ)) + 0 ≤ 2 :=
        hy.2 i
      rw [C.degree,zero]
      linarith only [bound]
    have bound := leg.upper R l ev valid miss
    change value P.w X + P.O.score r + P.bookScore T own a b Y ≤ P.opt 0 at bound
    rw [C.value,zero,add_zero,add_assoc] at bound
    exact bound

theorem HubPlan.deletes (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (C : G.Cut (P.removed T) H edge page) : (R.replace l ev C).Deletes :=
  R.residual_missing l ev C

theorem HubPlan.exact (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (C : G.Cut (P.removed T) H edge page) :
    (P.afterBooks T own a b edge page).opt 0 = P.opt 0 ∧ (P.residual page).card < P.T.card :=
  ⟨(R.replace l ev C).optimal,R.residual_less l ev C⟩

end TriangleFree.Forest.Model
