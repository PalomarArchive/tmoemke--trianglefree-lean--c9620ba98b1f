-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.ForwardPrice
public import TriangleFree.ForwardSum
public import TriangleFree.ForwardBalance

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X : Word m}

variable {pay : G.Page → Fin m}

theorem HubPlan.select_book (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X)
    (assign : P.Allocates T X pay) (he : e ∈ P.treeEdges T) :
    ∃ p U V, P.BookFits T X e p U V ∧
      (∑ K ∈ P.charged T X pay e, P.pagePrice a b K) ≤
        P.budget a b e / 2 * (((P.routed T X e).card : ℚ) - bit (X e)) +
          P.bookValue T own a b e p U V - P.oldSpokes T own X e := by
  let i := (G.edge e).1
  let j := (G.edge e).2
  have link : G.Links e i j := G.links_edge e
  have props (K) (hk : K ∈ P.charged T X pay e) :
      K ∈ P.chords T X ∧ e ∈ K.val ∧ X e = false ∧ P.Thin T X e := by
    obtain ⟨h,eq⟩ := mem_charged.mp hk
    exact ⟨h,eq ▸ (assign K h).2⟩
  have sub : P.charged T X pay e ⊆ P.routed T X e :=
    fun K h => mem_routed.mpr ⟨(props K h).1,(props K h).2.1⟩
  apply R.localBound l ev he (X e) (P.routed T X e).card (P.charged T X pay e)
    (P.fan T X e i) (P.fan T X e j) (P.quoteAt T own e i) (P.quoteAt T own e j)
    (P.extraAt T own a b e i j) (P.extraAt T own a b e j i)
  · exact disjoint_left.mpr fun K hk mem =>
      disjoint_left.mp (P.chords_disjoint_fan T X e i) (props K hk).1 (mem_inter.mp mem).1
  · exact card_le_card sub
  · intro K hk
    rcases mem_union.mp hk with hit|leaf
    · exact ⟨(mem_chords.mp (props K hit).1).1,(props K hit).2.1⟩
    obtain ⟨h,_,_,_,_,_,H,_⟩ := mem_fan.mp (mem_inter.mp leaf).1
    exact ⟨h,H.mem⟩
  · intro sel
    refine ⟨eq_empty_of_forall_notMem ?_,avoid.no_full link he sel⟩
    intro K hk
    exact Bool.false_ne_true ((props K hk).2.2.1.symm.trans sel)
  · exact R.fan_cap l ev cap he link
  · exact R.fan_cap l ev cap he link.symm
  · exact R.routed_room l ev cap he link
  · intro over
    apply eq_empty_of_forall_notMem
    intro K hk
    have hu := (props K hk).2.2.2 _ _ link
    have hv := (props K hk).2.2.2 _ _ link.symm
    omega
  · intro K hk
    obtain ⟨mem,w,out,f,g,H⟩ := fan_frame link hk
    exact ⟨P.extraAt_nonneg _ _ _ _ _ _ _ _,P.extraAt_nonneg _ _ _ _ _ _ _ _,
      R.move_price l ev he H mem out,R.move_price l ev he H.flip mem out⟩

/-- All assignments are chosen together. There is one common charge map
for all books and both sides of each chord. -/
theorem HubPlan.forward_books (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (cap : ∀ i, G.degree X i ≤ 2) (avoid : P.AvoidBundle T X) :
    ∃ (p : Fin m → Bool) (U V : Fin m → Finset G.Page),
      (∀ e ∈ P.treeEdges T, P.BookFits T X e (p e) (U e) (V e)) ∧
      (∑ e ∈ P.treeEdges T, (P.w e - P.half T own e) * bit (X e)) +
        (∑ K ∈ P.chords T X, (P.w (P.chordOf T K) - P.half T own (P.chordOf T K))) +
        (∑ e ∈ P.treeEdges T, P.oldSpokes T own X e) ≤
      ∑ e ∈ P.treeEdges T, P.bookValue T own a b e (p e) (U e) (V e) := by
  obtain ⟨pay,assign⟩ := R.allocate l ev cap avoid
  choose! p U V fit using fun e (he : e ∈ P.treeEdges T) => R.select_book l ev cap avoid assign he
  exact ⟨p,U,V,fun e he => (fit e he).1,
    R.forward_sum l ev assign (fun e => P.bookValue T own a b e (p e) (U e) (V e))
      (P.oldSpokes T own X) (fun e he => (fit e he).2)⟩

end TriangleFree.Forest.Model
