-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.MarkLeafMove

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset Signs
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g i j : Fin m} {K L : G.Page} {X Y M N : Word m}

/-- For a fixed tree edge, each leaf spoke is private. -/
theorem HubPlan.leaf_private (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (hk : P.Leaf T X Y e K) (hl : L ∈ P.T)
    (ki : i ∈ K.val) (li : i ∈ L.val) (ne : i ≠ e) : K = L := by
  obtain ⟨sk,_,_,out,_,_,_,_,H⟩ := hk
  simp only [H.eq,mem_insert,mem_singleton] at ki
  rcases ki.resolve_left ne with rfl|rfl
  · exact (R.private_spoke l ev H.flip sk he out _ hl li).symm
  exact (R.private_spoke l ev H sk he out _ hl li).symm

def LeafPairs (P : Model G β) (T : Finset (Fin n)) (M N : Word m) (e : Fin m)
    (J : Fin n → Fin m → Fin m → Prop) : Prop :=
  (∀ v, Prescription (J v)) ∧
  (∀ v i j, J v i j → ∃ K, P.Leaf T M N e K ∧ i ∈ K.val ∧ j ∈ K.val ∧
    ((G.edge i).1 = v ∨ (G.edge i).2 = v) ∧ M i ≠ N i ∧ M j = N i) ∧
  (∀ K, P.Leaf T M N e K → ∃ v i j, J v i j ∧ i ∈ K.val ∧ j ∈ K.val)

theorem HubPlan.leaf_selected (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (other : ∀ i, G.degree Y i ≤ 2) (avoid : P.AvoidBundle T X)
    (away : P.AvoidBundle T Y) (he : e ∈ P.treeEdges T) (sel : X e = true) :
    ∃ J, P.LeafPairs T X Y e J := by
  obtain ⟨endAt,inj,ok⟩ := R.leaf_end l ev cap other avoid he (G.links_edge e) sel
  let I := { K : G.Page // P.Leaf T X Y e K }
  choose t p q pair use using fun K : I =>
    K.property.move he (G.links_edge e) sel avoid away endAt (ok K)
  let J := fun v i j => ∃ K : I, t K = v ∧
    ((p K = i ∧ q K = j) ∨ (q K = i ∧ p K = j))
  have red {K L : I} (site : t K = t L) (eq : p K = p L) : K = L := by
    apply Subtype.ext
    by_cases edge : p K = e
    · obtain ⟨k,ak⟩ := use K edge
      obtain ⟨j,aj⟩ := use L (eq.symm.trans edge)
      exact inj k j (ak.trans (site.trans aj.symm))
    exact R.leaf_private l ev he K.property L.property.1 (pair K).left
      (eq.symm ▸ (pair L).left) edge
  have blue {K L : I} (eq : q K = q L) : K = L := by
    apply Subtype.ext
    have ne : q K ≠ e := fun same =>
      Bool.false_ne_true ((pair K).ro.symm.trans ((congrArg X same).trans sel))
    exact R.leaf_private l ev he K.property L.property.1 (pair K).right
      (eq.symm ▸ (pair L).right) ne
  have diff (K L : I) : p K ≠ q L := fun same =>
    Bool.false_ne_true.symm ((pair K).li.symm.trans ((congrArg X same).trans (pair L).ro))
  refine ⟨J,?_,?_,?_⟩
  · intro v
    constructor
    · rintro i j ⟨K,h,⟨a,b⟩|⟨a,b⟩⟩
      · exact ⟨K,h,.inr ⟨b,a⟩⟩
      exact ⟨K,h,.inl ⟨b,a⟩⟩
    · rintro i j ⟨K,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact diff K K
      exact (diff K K).symm
    rintro i j k ⟨K,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨L,h,⟨eq,rfl⟩|⟨eq,rfl⟩⟩
    · exact congrArg q (red h eq).symm
    · exact (diff K L eq.symm).elim
    · exact (diff L K eq).elim
    exact congrArg p (blue eq).symm
  · rintro v i j ⟨K,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · have h := pair K
      exact ⟨_,K.property,h.left,h.right,h.meetL,by simp [h.li,h.lo],h.ro.trans h.lo.symm⟩
    have h := pair K
    exact ⟨_,K.property,h.right,h.left,h.meetR,by simp [h.ro,h.ri],h.li.trans h.ri.symm⟩
  intro K hk
  let a : I := ⟨K,hk⟩
  exact ⟨_,_,_,⟨a,rfl,.inl ⟨rfl,rfl⟩⟩,(pair a).left,(pair a).right⟩

end TriangleFree.Forest.Model
