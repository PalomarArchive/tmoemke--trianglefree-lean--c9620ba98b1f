-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookColor
public import TriangleFree.ForwardChoice
public import TriangleFree.MarkLeafTwo

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g i j : Fin m} {K L : G.Page} {X Y M N : Word m}

/-- Leaves with both spokes present in the other color must use
the base edge at distinct hubs. The chosen spoke is missing in X. -/
theorem HubPlan.leaf_end (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (other : ∀ i, G.degree Y i ≤ 2) (avoid : P.AvoidBundle T X)
    (he : e ∈ P.treeEdges T) (link : G.Links e u v) (sel : X e = true) :
    let A := P.fan T Y e u ∩ P.fan T Y e v
    ∃ endAt : G.Page → Fin n, Set.InjOn endAt (↑A : Set G.Page) ∧
      ∀ K ∈ A, (endAt K = u ∧ K ∉ P.fan T X e u) ∨ (endAt K = v ∧ K ∉ P.fan T X e v) := by
  let A := P.fan T Y e u ∩ P.fan T Y e v
  have sm : A.card ≤ 2 :=
    (card_le_card inter_subset_left).trans (R.fan_card l ev other he link)
  have one (K : G.Page) (_ : K ∈ A) : K ∉ P.fan T X e u ∨ K ∉ P.fan T X e v := by
    by_contra! h
    have mem := mem_inter.mpr h
    rw [avoid.no_full link he sel] at mem
    exact notMem_empty _ mem
  have two {r t} (ln : G.Links e r t) (K : G.Page) (_ : K ∈ A)
      (L : G.Page) (_ : L ∈ A) (ne : K ≠ L) :
      K ∉ P.fan T X e r ∨ L ∉ P.fan T X e r := by
    by_contra! h
    have bound := R.fan_cap l ev cap he ln
    rw [sel] at bound
    change (P.fan T X e r).card + 1 ≤ 2 at bound
    exact ne (card_le_one.mp (show (P.fan T X e r).card ≤ 1 by omega) _ h.1 _ h.2)
  obtain ⟨pick,inj,ok⟩ := leaf_two A _ _ sm one (two link) (two link.symm)
  refine ⟨fun K => if pick K then v else u,?_,?_⟩
  · intro K k L j eq
    apply inj k j
    cases a : pick K <;> cases b : pick L <;> simp [a,b,link.ne,link.ne.symm] at eq ⊢
  intro K h
  cases a : pick K
  · exact .inl ⟨by simp [a],(ok K h).1 a⟩
  exact .inr ⟨by simp [a],(ok K h).2 a⟩

end TriangleFree.Forest.Model
