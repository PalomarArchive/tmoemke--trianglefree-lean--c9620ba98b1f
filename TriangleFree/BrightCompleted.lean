-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.BrightHybrid

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g c i j : Fin m} {K L : G.Page} {M N X : Word m}
    {pay : G.Page → Fin m} {J : Fin n → Fin m → Fin m → Prop} {x : Word m × β}

open Query

variable {k : ℕ} {H : Graph n k}
    {ι : Fin m → Fin k} {U V : Finset (Fin n)} {B : Word k}
    {y z : Transcript n k} {A : G.StepRule ι B (P.removed T)}

/-- Every completed chart supplies the unconditional price comparison
for its book on the admissible hybrids. Both the assignments and the
additional transfers are fixed before the trail grouping is known. -/
theorem HubPlan.hybrid_chart (R : P.HubPlan S T a b d own) (l : P.Laws)
    (ev : P.EvenExchange) (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (supply : P.Supplied T B ι A) (inj : Function.Injective ι)
    (same : ∀ i, G.edge i = H.edge (ι i)) (ref : x.1 = B ∘ ι)
    (read : H.Completed B U V y z) (ok : H.Admissible B z)
    (e : ↥(P.treeEdges T)) (agree : TipTest n m) :
    let N := reported y ∘ ι
    P.Offer T a b e.val x.1 N
      ((∑ K ∈ P.charged T N (P.darkChoice T x.1 N) e.val, P.pagePrice a b K) +
       (∑ j, P.transfer T a b x.1 N agree (.inl e) j))
      (P.HybridTest T x.1 N agree (ChartTurn H U V y A) e.val) := by
  apply R.hybrid_offer l ev hx px (feasible_pull inj same read.feasible)
  · rw [ref]
    exact litPages_short P same read.screens.short e.val
  rw [ref,P.wordChoice_chart T same B read.legal]
  exact supply.report l inj same read ok

end TriangleFree.Forest.Model
