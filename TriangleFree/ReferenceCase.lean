-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ReferenceCredit
public import TriangleFree.ReferencePrivate
public import TriangleFree.ReferenceSides

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {x : Word m × β} {pay : G.Page → Fin m}

/-- A nonempty book at an absent shared edge of an optimum consists of
two complete tips. If one is centered the two charges exhaust the budget. -/
theorem HubPlan.absent_shared (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (off : x.1 e = false) (sh : P.Shared e) :
    let U := P.fan T x.1 e (G.edge e).1
    let V := P.fan T x.1 e (G.edge e).2
    let A := P.routed T x.1 e
    U = V ∧ (A ∪ U = ∅ ∨
      ((A ∪ U).card = 2 ∧
        (∀ K ∈ A ∪ U, ∃ w f g, Frame K w (G.edge e).1 (G.edge e).2 e f g ∧
          x.1 f = true ∧ x.1 g = true) ∧
        (A.Nonempty → (∑ K ∈ A ∪ U, P.pagePrice a b K) = P.budget a b e))) := by
  let U := P.fan T x.1 e (G.edge e).1
  let A := P.routed T x.1 e
  have E := G.links_edge e
  have same := R.equal_fans l ev hx px he off E
  refine ⟨same,?_⟩
  rcases eq_empty_or_nonempty (A ∪ U) with empty|pos
  · exact .inl empty
  have full (K) (hk : K ∈ A ∪ U) : K ∈ P.T ∧
      ∃ w f g, Frame K w (G.edge e).1 (G.edge e).2 e f g ∧ x.1 f = true ∧ x.1 g = true := by
    rcases mem_union.mp hk with chord|spoke
    · exact ⟨(mem_chords.mp (mem_routed.mp chord).1).1,
        R.routed_complete l ev hx px he off E chord⟩
    obtain ⟨h,w,_,f,g,J⟩ := fan_frame E (mem_union_left _ spoke)
    exact ⟨h,w,f,g,J,(J.flip.fan_iff.mp (same ▸ (show K ∈ P.fan T x.1 e (G.edge e).1
      from spoke))).2.2,(J.fan_iff.mp spoke).2.2⟩
  obtain ⟨K,hk⟩ := pos
  obtain ⟨h,_,_,_,J,hf,hg⟩ := full _ hk
  obtain ⟨L,_,ne,_,_,_,_,_,_,_,_,eq⟩ := R.reference_square l ev hx px he sh off J h hf hg
  have two : (A ∪ U).card = 2 := (congrArg Finset.card eq).trans (card_pair ne.symm)
  exact .inr ⟨two,fun L hl => (full L hl).2,R.square_charge l ev hx px he off same two⟩

theorem HubPlan.absent_private (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (off : x.1 e = false) (pr : ¬P.Shared e)
    (hk : K ∈ P.routed T x.1 e) : P.pagePrice a b K = P.budget a b e := by
  obtain ⟨pay,assign⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
  apply R.private_budget l ev he off pr hk
  have upper := R.reference_upper l ev hx px assign he
  rw [R.routed_charge l ev hx px he off assign] at upper
  exact upper

end TriangleFree.Forest.Model
