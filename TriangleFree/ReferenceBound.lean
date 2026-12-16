-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookReplacement

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {x : Word m × β} {pay : G.Page → Fin m}

omit [Fintype β] in
theorem optimal_cap (hx : P.Valid 0 x) (i : Fin n) : G.degree x.1 i ≤ 2 := by
  have h : G.degree x.1 i + P.O.load x.2 i + 0 ≤ 2 := hx.2 i
  linarith only [h,P.O.nonneg x.2 i]

theorem optimal_avoid (hx : P.Valid 0 x) (T : Finset (Fin n)) : P.AvoidBundle T x.1 :=
  fun K hk => hx.1 K hk.1

theorem HubPlan.reference_bound (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (p : Fin m → Bool) (U V : Fin m → Finset G.Page)
    (fit : ∀ e ∈ P.treeEdges T, P.BookFits T x.1 e (p e) (U e) (V e)) :
    (∑ e ∈ P.treeEdges T, P.bookValue T own a b e (p e) (U e) (V e)) ≤
      (∑ e ∈ P.treeEdges T, (P.w e - P.half T own e) * bit (x.1 e)) +
      (∑ K ∈ P.chords T x.1, (P.w (P.chordOf T K) - P.half T own (P.chordOf T K))) +
      ∑ e ∈ P.treeEdges T, P.oldSpokes T own x.1 e := by
  let X := x.1
  let Y : Selection G :=
    ⟨fun i => ⟨P.occupied T X i,Nat.lt_succ_of_le (P.occupied_cap T X (optimal_cap hx) i)⟩,p,U,V⟩
  have valid (e) (he : e ∈ P.treeEdges T) : ValidBook (X e) (P.routed T X e).card
      (P.fan T X e (G.edge e).1) (P.fan T X e (G.edge e).2) (p e) (U e) (V e) := fit e he
  have leg : P.Legal T Y := by
    refine ⟨?_,fun e he => (valid e he).left,fun e he => (valid e he).right,
      fun i hi => R.hub_even l ev X i p U V valid hi⟩
    intro e he K hk
    change K ∈ U e ∪ V e at hk
    rw [(valid e he).union] at hk
    exact fan_frame (G.links_edge e) hk
  have load (i) : P.bookLoad T Y i = P.occupied T X i := by
    by_cases hi : i ∈ T
    · rw [bookLoad,ite_eq_left hi]
    rw [bookLoad,ite_eq_right hi]
    exact (R.tip_eq l ev X i p U V valid hi).symm
  obtain ⟨k,H,edge,page,C⟩ := G.cut (P.removed T)
  let y := (X ∘ edge,x.2,(⟨Y,leg⟩ : {Z // P.Legal T Z}))
  have hy : (P.afterBooks T own a b edge page).Valid 0 y := by
    refine ⟨fun L hl => (R.replace l ev C).avoids (x := x) hl
      (hx.1 _ ((P.residual_mem page L).mp hl)),?_⟩
    intro i
    change H.degree (X ∘ edge) i + (P.O.load x.2 i + (P.bookLoad T Y i : ℚ)) + 0 ≤ 2
    rw [load,P.occupied_cast,← add_assoc,add_right_comm (H.degree _ i),← C.degree]
    exact hx.2 i
  have up := (R.replace l ev C).bound y hy
  rw [← px] at up
  change value (P.w ∘ edge) (X ∘ edge) + (P.O.score x.2 + P.bookScore T own a b Y) ≤
    value P.w X + P.O.score x.2 at up
  rw [C.value,bookScore] at up
  rw [← R.removed_price l ev x.1]
  dsimp only [Y,X] at up
  linarith only [up]

end TriangleFree.Forest.Model
