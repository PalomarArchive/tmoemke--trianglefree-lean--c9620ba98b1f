-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkLoss

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {agree : TipTest n m}

variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

/-- The sender comparison. No assumption on the new allocation's
choice at a visible chord beyond validity is used. On an invisible
chord the deterministic rule prefers the dry partner, if available.
Charges and signs are fixed before arbitrary switches are tested. -/
theorem HubPlan.dark_payment (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (miss : x.1 e = false) (off : N e = false)
    (cap : ∀ i, G.degree N i ≤ 2) (alloc : P.Allocates T N (P.wordChoice T N)) :
    P.Offer T a b e x.1 N
      ((∑ K ∈ P.charged T N (P.darkChoice T x.1 N) e, P.pagePrice a b K) -
       (∑ K ∈ P.exports (P.RedSend T x.1 N agree) e, P.pagePrice a b K) -
       (∑ K ∈ P.exports (P.BlueSend T x.1 N agree) e, P.pagePrice a b K))
      (P.DarkTest T x.1 N agree e) := by
  have pay := R.dark_partners l ev hx px alloc
  refine R.offer_missing l ev he hx px miss off pay (R.dark_outgoing l ev hx px) ?_ ?_
  · intro X h
    rcases h.mix e with k|k
    · exact k.trans miss
    exact k.trans off
  intro X h over K hit on
  by_cases old : K ∈ P.routed T x.1 e
  · exact .inl (R.red_loss l ev he hx px miss off h over on old)
  have new := (mem_union.mp hit).resolve_left old
  refine .inr (R.blue_loss l ev he hx px miss off h over on cap new ?_)
  cases sel : x.1 (P.chordOf T K)
  · rfl
  have seen := (P.chords_mask l T N K).mp (mem_charged.mp new).1
  exact (old (mem_routed.mpr ⟨(P.chords_mask l T x.1 K).mpr ⟨seen.1,sel⟩,
    (billed_at pay hit).2⟩)).elim

end TriangleFree.Forest.Model
