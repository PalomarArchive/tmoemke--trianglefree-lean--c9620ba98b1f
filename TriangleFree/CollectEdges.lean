-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.CollectLeaf

@[expose] public section

/-! The selected edges of a single book are its chosen base and
its two spoke sets. Each admissible choice comes from an edge word. -/
namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e : Fin m} {K : G.Page}
    {α : Type} [AddCommMonoid α]

omit [Fintype β] in
theorem bookSpokes_filter (P : Model G β) (T : Finset (Fin n)) (e : Fin m) (X : Word m) :
    (P.bookSpokes T (fun _ => true) e).filter (fun t => X t = true) = P.bookSpokes T X e := by
  ext g
  rw [mem_filter,mem_bookSpokes,mem_bookSpokes]
  constructor
  · rintro ⟨⟨u,v,h,K,hk,rfl⟩,sel⟩
    exact ⟨u,v,h,K,(fan_from h).mpr ⟨((fan_from h).mp hk).1,sel⟩,rfl⟩
  rintro ⟨u,v,h,K,hk,rfl⟩
  obtain ⟨leaf,sel⟩ := (fan_from h).mp hk
  exact ⟨⟨u,v,h,K,(fan_from h).mpr ⟨leaf,rfl⟩,rfl⟩,sel⟩

theorem HubPlan.ledger_sum (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (X : Word m) (c : Fin m → α) :
    (∑ t ∈ (P.ledger T e).filter (fun t => X t = true), c t) =
      (if X e = true then c e else 0) +
      ((∑ K ∈ P.fan T X e (G.edge e).1, c (spokeId e (G.edge e).1 K)) +
       (∑ K ∈ P.fan T X e (G.edge e).2, c (spokeId e (G.edge e).2 K))) := by
  have out : e ∉ P.bookSpokes T (fun _ => true) e := by
    intro mem
    obtain ⟨_,_,_,K,hk,eq⟩ := mem_bookSpokes.mp mem
    exact (P.spoke_removed he hk).2.2 (eq ▸ he)
  have diff : Disjoint (P.fanEdges T X e (G.edge e).1) (P.fanEdges T X e (G.edge e).2) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨K,hk,eq⟩ := mem_image.mp ht
    obtain ⟨L,hl,eq'⟩ := mem_image.mp ht'
    exact (G.links_edge e).ne (R.spoke_inj l ev he he hk hl (eq.trans eq'.symm)).2.1
  rw [ledger,sum_filter,sum_insert out,← sum_filter,P.bookSpokes_filter,bookSpokes,sum_union diff,
    R.sum_fanEdges l ev X he,R.sum_fanEdges l ev X he]

theorem HubPlan.realize_pick (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) {Z : Pick G} (ok : P.PickOK T e Z) :
    ∃ X, P.decodeBook T e X = Z := by
  obtain ⟨p,U,V⟩ := Z
  let x := (G.edge e).1
  let y := (G.edge e).2
  have E : G.Links e x y := G.links_edge e
  have left (K) (hk : K ∈ U) : P.LeafOn T e K := ok.1 _ (mem_union_left _ hk)
  have right (K) (hk : K ∈ V) : P.LeafOn T e K := ok.1 _ (mem_union_right _ hk)
  let A := U.image (spokeId e x) ∪ V.image (spokeId e y)
  let X : Word m := fun t => if t = e then p else decide (t ∈ A)
  have test (u v) (link : G.Links e u v) (K) (leaf : P.LeafOn T e K) :
      X (spokeId e u K) = true ↔ (u = x ∧ K ∈ U) ∨ (u = y ∧ K ∈ V) := by
    have mem : K ∈ P.fan T (fun _ => true) e u := (fan_from link).mpr ⟨leaf,rfl⟩
    have ne : spokeId e u K ≠ e := fun eq => (P.spoke_removed he mem).2.2 (eq.symm ▸ he)
    simp only [X,ne,ite_false,decide_eq_true_eq,A,mem_union,mem_image]
    constructor
    · rintro (⟨L,hl,eq⟩|⟨L,hl,eq⟩)
      · obtain ⟨_,rfl,rfl⟩ := R.spoke_inj l ev he he mem (left L hl).all_fans.1 eq.symm
        exact .inl ⟨rfl,hl⟩
      obtain ⟨_,rfl,rfl⟩ := R.spoke_inj l ev he he mem (right L hl).all_fans.2 eq.symm
      exact .inr ⟨rfl,hl⟩
    rintro (⟨rfl,hk⟩|⟨rfl,hk⟩)
    · exact .inl ⟨K,hk,rfl⟩
    · exact .inr ⟨K,hk,rfl⟩
  have eqU : P.fan T X e x = U := by
    ext K
    rw [fan_from E]
    constructor
    · rintro ⟨leaf,sel⟩
      exact ((test _ _ E K leaf).mp sel).elim And.right (fun h => (E.ne h.1).elim)
    intro hk
    exact ⟨left K hk,(test _ _ E K (left K hk)).mpr (.inl ⟨rfl,hk⟩)⟩
  have eqV : P.fan T X e y = V := by
    ext K
    rw [fan_from E.symm]
    constructor
    · rintro ⟨leaf,sel⟩
      exact ((test _ _ E.symm K leaf).mp sel).elim (fun h => (E.ne.symm h.1).elim) And.right
    intro hk
    exact ⟨right K hk,(test _ _ E.symm K (right K hk)).mpr (.inr ⟨rfl,hk⟩)⟩
  refine ⟨X,?_⟩
  change (X e,P.fan T X e x,P.fan T X e y) = (p,U,V)
  rw [eqU,eqV]
  simp [X]

end TriangleFree.Forest.Model
