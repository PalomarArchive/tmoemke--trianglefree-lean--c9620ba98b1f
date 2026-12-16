-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.HubOrdinary
public import TriangleFree.HubTrim
public import TriangleFree.HubPair
public import TriangleFree.HubCover

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b k i j p v : Fin n} {U V : Finset (Fin n)}
    {d e : Fin m} {K L : G.Page} {x y : Word m × β}
variable {S T : Finset (Fin n)} {own : Fin m → Fin n} {W B L' : ℚ}

theorem HubPlan.total (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange) :
    P.opt (del T) = P.opt 0 - ∑ v ∈ T, P.assigned T own v := by
  have big := R.core.big.trans_le (card_le_card R.sub)
  have cost := R.owner.cost l ev R.ab (R.sub R.first) (R.sub R.second) R.tree Subset.rfl big
  simp only [R.sub R.second,not_true_eq_false,and_false,ite_false,add_zero,loss] at cost
  linarith only [cost]

theorem HubPlan.prices (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T) (hk : K ∈ P.T) (ek : e ∈ K.val) :
    P.adjustedLength (P.assigned T own) e = P.budget a b e ∧
    0 < P.pagePrice a b K ∧ P.pagePrice a b K ≤ P.budget a b e ∧
    ∀ L ∈ P.T, K ≠ L → e ∈ L.val →
      P.pagePrice a b K < P.budget a b e ∧ P.pagePrice a b K + P.pagePrice a b L ≤ P.budget a b e := by
  have mem := R.sub R.first
  have conn := R.tree.connected mem (mem_treeEdges.mp he).2.1
  refine ⟨R.owner.length l ev R.ab mem (R.sub R.second) he,?_,(R.kept l ev he).2.2 K hk ek,?_⟩
  · apply add_pos_of_pos_of_nonneg (l.pages K hk)
    split
    · exact P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
    · exact le_rfl
  · intro L hl ne el
    exact ⟨l.page_strict ev R.edge R.strong conn hk hl ne ek el,
      l.adjusted_pair ev R.edge R.strong conn hk hl ne ek el⟩

theorem HubPlan.spoke {w u : Fin n} {f g : Fin m}
    (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (he : e ∈ P.treeEdges T) (out : w ∉ T) :
    (P.w g - P.assigned T own u / 2) - (P.w f - P.assigned T own v / 2) ≤
      P.budget a b e / 2 + (if u = a ∧ v = b then P.rebate a b else 0) := by
  have old : e ∈ P.treeEdges S := by
    rcases R.classify l ev H hk he with ⟨_,mem⟩|⟨hf,_⟩|⟨hg,_⟩
    · exact mem
    · exact (out ((link_treeEdges H.F (mem_treeEdges.mp hf).1).mp hf).1).elim
    · exact (out ((link_treeEdges H.H (mem_treeEdges.mp hg).1).mp hg).1).elim
  have cost := (R.prices l ev he hk H.mem).1
  have eq : P.budget a b e = 2*P.w e - P.assigned T own u - P.assigned T own v := by
    rw [← cost,adjustedLength]
    rcases H.E with h|h
    · rw [h]
    · rw [h]
      ring
  have nn : 0 ≤ (if u = a ∧ v = b then P.rebate a b else 0) := by
    split
    · exact P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
    · exact le_rfl
  by_cases fx : P.Eligible f
  · linarith only [eq,nn,(R.trimmed_side l ev H hk old out fx).2.2.1]
  by_cases gx : P.Eligible g
  · linarith only [eq,nn,(R.trimmed_side l ev H.flip hk old out gx).2.2.2]
  linarith only [eq,R.ordinary l H hk old gx fx]

/-- Every shared edge belongs to a priced bundle. The same choice works
before any pair of slots, exterior word or violated page is specified. -/
theorem Shared.plan (seed : P.Shared e) (l : P.Laws) :
    ∃ S T a b d own, P.HubPlan S T a b d own ∧ e ∈ P.treeEdges S := by
  obtain ⟨S,core,inside⟩ := seed.spine l
  obtain ⟨T,a,b,d,own,R⟩ := core.plan l
  exact ⟨S,T,a,b,d,own,R,inside⟩

end TriangleFree.Forest.Model

namespace TriangleFree.Forest.Stage
variable {n : ℕ} {A : Stage n}

theorem Valued.price_overlap (h : A.Valued) (ready : A.model.Ready) (overlap : ¬ A.Separated) :
    ∃ S T a b d own, A.model.HubPlan S T a b d own ∧
      A.model.opt (del T) = A.model.opt 0 - (∑ v ∈ T, A.model.assigned T own v) ∧
      ∀ e ∈ A.model.treeEdges T, ∀ K ∈ A.model.T, e ∈ K.val →
        0 < A.model.pagePrice a b K ∧ A.model.pagePrice a b K ≤ A.model.budget a b e := by
  obtain ⟨laws,ev,_⟩ := h.rules ready
  obtain ⟨K,hk,L,hl,ne,e,ek,el⟩ := Stage.overlap overlap
  have seed : A.model.Shared e := ⟨K,hk,L,hl,ne,ek,el⟩
  obtain ⟨S,T,a,b,d,own,R,_⟩ := seed.plan laws
  refine ⟨S,T,a,b,d,own,R,R.total laws ev,?_⟩
  intro f hf J hj fj
  have c := R.prices laws ev hf hj fj
  exact ⟨c.2.1,c.2.2.1⟩

end TriangleFree.Forest.Stage
