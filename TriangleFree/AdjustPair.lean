-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.AdjustHard
public import TriangleFree.AdjustWeights

@[expose] public section

/-! The two adjusted page prices fit the adjusted budget on every
shared edge of the component. In particular either price fits strictly. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v x y : Fin n} {d e f g h i : Fin m} {K L : G.Page}

/-- Two raised prices require incidence at a. A single raised price
needs additional work only when neither endpoint is a. -/
theorem Frame.adjusted (H : Frame K x u v e f g) (J : Frame L y u v e h i)
    (l : P.Laws) (ev : P.EvenExchange) (ba : G.Links d b a) (strong : P.Strong d)
    (pos : 0 < P.rebate a b) (conn : Relation.EqvGen P.Adj a u)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (ne : K ≠ L) :
    P.pagePrice a b K + P.pagePrice a b L ≤ P.budget a b e := by
  have base := l.sharedBound hk hl ne H.mem J.mem
  unfold pagePrice budget
  by_cases be : G.incidence b e = 1
  · have hb : Touch G K b := ⟨e,H.mem,be⟩
    have hb' : Touch G L b := ⟨e,J.mem,be⟩
    simpa [be,hb,hb'] using base
  have bu : b ≠ u := fun eq => be (by simp [H.E.incidence,eq])
  have bv : b ≠ v := fun eq => be (by simp [H.E.incidence,eq])
  by_cases ae : G.incidence a e = 1
  · have cond : G.incidence a e = 1 ∧ G.incidence b e ≠ 1 := ⟨ae,be⟩
    rw [ite_eq_left cond]
    split_ifs with k j j
    · have bx : b ≠ x := fun eq => k.2 (H.touch.mpr (.inl eq))
      have by' : b ≠ y := fun eq => j.2 (J.touch.mpr (.inl eq))
      have both : P.gain K + P.gain L + P.rebate a b ≤ P.q e := by
        have ends : a = u ∨ a = v := by
          by_contra no
          rw [H.E.incidence,ite_eq_right no] at ae
          norm_num at ae
        rcases ends with rfl|rfl
        · exact first_charge H J l ev hk hl ne ba strong pos bv bx by'
        · exact first_charge H.flip J.flip l ev hk hl ne ba strong pos bu bx by'
      linarith only [both]
    all_goals linarith only [base,pos]
  have cond : ¬(G.incidence a e = 1 ∧ G.incidence b e ≠ 1) := fun c => ae c.1
  rw [ite_eq_right cond]
  have neither : ¬(a = u ∨ a = v) := fun c => ae (by rw [H.E.incidence,ite_eq_left c])
  by_cases k : Touch G K a ∧ ¬ Touch G K b
  · rw [ite_eq_left k]
    have ax := (H.touch.mp k.1).resolve_right neither
    have ay : a ≠ y := fun e => H.tips_ne J ne (ax.symm.trans e)
    rw [ite_eq_right (fun c => ay ((J.touch.mp c.1).resolve_right neither))]
    subst x
    linarith only [disjoint_charge H J l ev hk hl ne ba strong pos bu bv conn]
  rw [ite_eq_right k]
  split_ifs with j
  · have ay := (J.touch.mp j.1).resolve_right neither
    subst y
    linarith only [disjoint_charge J H l ev hl hk ne.symm ba strong pos bu bv conn]
  · simpa using base

theorem Laws.adjusted_pair (l : P.Laws) (ev : P.EvenExchange) (ba : G.Links d b a)
    (strong : P.Strong d) (conn : Relation.EqvGen P.Adj a (G.edge e).1)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (ne : K ≠ L) (ek : e ∈ K.val) (el : e ∈ L.val) :
    P.pagePrice a b K + P.pagePrice a b L ≤ P.budget a b e := by
  rcases (P.rebate_nonneg l.exchange l.sharedBound ba.symm (P.strong_eligible strong)).eq_or_lt
    with zero|pos
  · simpa [pagePrice,budget,← zero] using l.sharedBound hk hl ne ek el
  have he := G.links_edge e
  obtain ⟨x,g,f,hg,hf,eqK⟩ := he.spokes K ek
  obtain ⟨y,i,h,hi,hh,eqL⟩ := he.spokes L el
  have H : Frame K x _ _ e f g := ⟨he,hf.symm,hg.symm,by rw [eqK,pair_comm g f]⟩
  have J : Frame L y _ _ e h i := ⟨he,hh.symm,hi.symm,by rw [eqL,pair_comm i h]⟩
  exact H.adjusted J l ev ba strong pos conn hk hl ne

theorem Laws.page_strict (l : P.Laws) (ev : P.EvenExchange) (ba : G.Links d b a)
    (strong : P.Strong d) (conn : Relation.EqvGen P.Adj a (G.edge e).1)
    (hk : K ∈ P.T) (hl : L ∈ P.T) (ne : K ≠ L) (ek : e ∈ K.val) (el : e ∈ L.val) :
    P.pagePrice a b K < P.budget a b e := by
  have pos : 0 < P.pagePrice a b L := by
    unfold pagePrice
    apply add_pos_of_pos_of_nonneg (l.pages L hl)
    split
    · exact P.rebate_nonneg l.exchange l.sharedBound ba.symm (P.strong_eligible strong)
    · exact le_rfl
  exact (lt_add_of_pos_right _ pos).trans_le (l.adjusted_pair ev ba strong conn hk hl ne ek el)

end TriangleFree.Forest.Model
