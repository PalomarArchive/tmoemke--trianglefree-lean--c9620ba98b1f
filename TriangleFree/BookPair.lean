-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookRestore
public import TriangleFree.BookMove
public import TriangleFree.BookLabel

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}
variable {ι : Type} [DecidableEq ι] {A : Finset ι} {C : Finset (ι × ι)}
    {f h u : ι → Fin n} {tag : ι → Option (Fin m)} {g : ι → ℚ} {s t : ι}
    {pages : Fin m → Finset G.Page} {q r : ι × ι}

/-- Restore the two actual spokes, then compare the shifted and original
endpoints. A positive correction requires precisely both spokes of a
completed page on the route between the original hubs. -/
theorem BookSlots.pair (D : P.BookSlots T own a b A f h u tag g pages)
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hs : s ∈ A) (ht : t ∈ A) (ne : s ≠ t)
    (hx : P.Valid (demand T f {s,t}) x) (miss : Blank (P.removed T) x.1) :
    ∃ (path : Finset (Fin m)) (hit : Option (Fin m × G.Page)),
      (∃ V ⊆ T, ∃ W B L, P.Route (h s) (h t) V W B L ∧ path = P.treeEdges V) ∧
      (∀ e K, hit = some (e,K) →
        e ∈ P.treeEdges T ∧ e ∈ path ∧ K ∈ pages e ∧ Label tag s t e K) ∧
      P.pay x - P.opt (del T) + (g s + g t) ≤
        (P.assigned T own (h s) / 2 + P.assigned T own (h t) / 2) -
          (∑ e ∈ path, P.budget a b e / 2) + hitPrice (P.pagePrice a b) hit := by
  obtain ⟨y,hy,ext,pay,origin⟩ := D.restore R l ev hs ht ne hx miss
  obtain ⟨U,su,W,B,L,r⟩ := R.tree _ (D.hub R hs) _ (D.hub R ht)
  obtain ⟨V,sv,_,_,_,z⟩ := R.tree _ (D.slot s hs).hub _ (D.slot t ht).hub
  have cmp := D.compare R l ev hs ht r z su sv
  unfold allowance at cmp
  rcases R.pair l ev z sv hy ext with safe|⟨K,leaf,cost⟩
  · refine ⟨P.treeEdges U,none,⟨U,su,W,B,L,r,rfl⟩,by simp,?_⟩
    simp only [hitPrice,div_eq_mul_inv,← sum_mul]
    unfold allowance at safe
    simp only [div_eq_mul_inv] at cmp safe
    linarith only [cmp,pay,safe]
  · obtain ⟨e,he,hij,mem,lab⟩ := D.identify hs ht origin leaf
    refine ⟨P.treeEdges U,some (e,K),⟨U,su,W,B,L,r,rfl⟩,?_,?_⟩
    · intro t J hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨he,edge_inside hij (mem_treeEdges.mp he).1 r.first r.last,mem,lab⟩
    · simp only [hitPrice,div_eq_mul_inv,← sum_mul]
      unfold allowance at cost
      simp only [div_eq_mul_inv] at cmp cost
      linarith only [cmp,pay,cost]

end TriangleFree.Forest.Model
