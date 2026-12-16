-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BookReplacement

@[expose] public section

/-! A singleton leaf spoke in an optimum must be a trimmed partner.
The strict gap that caused the trimming makes the cost of moving this
spoke strictly less than the half budget. -/
namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K : G.Page} {x : Word m × β}

theorem HubPlan.reference_leaf (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (he : e ∈ P.treeEdges T) (miss : x.1 e = false)
    (H : Frame K w u v e f g) (hk : K ∈ P.T) (out : w ∉ T)
    (sf : x.1 f = true) (mg : x.1 g = false) :
    P.Shared e ∧ u = a ∧ v ≠ b ∧
      P.quoteAt T own e v K - P.quoteAt T own e u K < P.budget a b e / 2 := by
  have old : e ∈ P.treeEdges S := by
    rcases R.classify l ev H hk he with ⟨_,mem⟩|⟨hf,_⟩|⟨hg,_⟩
    · exact mem
    · exact (out ((link_treeEdges H.F (mem_treeEdges.mp hf).1).mp hf).1).elim
    · exact (out ((link_treeEdges H.H (mem_treeEdges.mp hg).1).mp hg).1).elim
  have shared := R.core.all e old
  have strong := shared.strong l
  have low := H.single_price l.exchange ev l.pages hk strong hx px miss sf mg
  have fx : P.Eligible f := by
    refine ⟨(l.pages K hk).trans_le low,?_⟩
    intro L hl fl
    obtain rfl := R.private_spoke l ev H.flip hk he out L hl fl
    exact low
  obtain ⟨rfl,vb,_⟩ := R.trimmed_side l ev H hk old out fx
  refine ⟨shared,rfl,vb,?_⟩
  have gap := R.trim_gap H hk old out fx
  have nn := P.rebate_nonneg l.exchange l.sharedBound R.edge.symm (P.strong_eligible R.strong)
  have bd : P.q f ≤ P.budget u b f := by
    unfold budget
    split <;> linarith only [nn]
  have strict : P.q f < P.gain K + P.rebate u b := by
    unfold pagePrice at gap
    split at gap <;> linarith only [bd,gap,nn]
  have pos : 0 < P.rebate u b := by linarith only [strict,low]
  have par := l.outward R.edge R.strong pos ⟨e,H.E,(mem_treeEdges.mp he).1⟩ vb.symm
  obtain ⟨wg,we,wf⟩ := H.trim_weights l ev hk strong par fx
  have rate := R.rate u R.first
  rw [ite_eq_left rfl] at rate
  rw [quoteAt,quoteAt,H.flip.spoke_id,H.spoke_id]
  linarith only [R.tree_weight l ev H.E he,strict,wg,we,wf,rate]

end TriangleFree.Forest.Model
