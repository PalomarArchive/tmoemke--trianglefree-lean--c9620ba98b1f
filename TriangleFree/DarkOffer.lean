-- SPDX-License-Identifier: Apache-2.0
module

public import TriangleFree.DarkDeduct

@[expose] public section

namespace TriangleFree.Forest.Model
open Graph Finset
open scoped Classical
variable {n m : ℕ} {G : Graph n m} {β : Type} [Fintype β]
    {P : Model G β} {a b u v w i j : Fin n} {S T : Finset (Fin n)}
    {own : Fin m → Fin n} {d e f g : Fin m} {K L : G.Page} {X M N : Word m}
    {x : Word m × β} {t : G.Page → Fin m}

variable {U V : Finset G.Page} {s : G.Page → Fin m} {test : Word m → Prop}
variable (R : P.HubPlan S T a b d own) (l : P.Laws) (ev : P.EvenExchange)
    (he : e ∈ P.treeEdges T)
include R l ev he

/-- An additive comparison at a doubly absent tree edge, allowing transfers.
The only hybrid condition beyond absence concerns active chords during
overloads. There is no assumption of uniqueness of an overloaded chord. -/
theorem HubPlan.offer_missing (hx : P.Valid 0 x) (px : P.pay x = P.opt 0)
    (miss : x.1 e = false) (_absent : N e = false)
    (pay : P.Partners T N t) (out : P.Outgoing T x.1 N t e U V s)
    (off : ∀ X, test X → X e = false)
    (loss : ∀ X, test X → P.Overloaded T e X →
      ∀ K ∈ P.billed T x.1 N t e, X (P.chordOf T K) = true →
        (K ∈ U ∧ X (s K) = false) ∨ K ∈ V) :
    P.Offer T a b e x.1 N ((∑ K ∈ P.charged T N t e, P.pagePrice a b K) -
      (∑ K ∈ U, P.pagePrice a b K) - (∑ K ∈ V, P.pagePrice a b K)) test := by
  let C := P.billed T x.1 N t e
  let F : Word m → ℚ := fun X =>
    P.pivotTax a b C (P.chordOf T) X + P.pivotTax a b U s X - P.pivotTax a b V (P.chordOf T) X
  refine ⟨-(∑ K ∈ U, P.pagePrice a b K),F,
    (WordLinear.add pivotTax_linear pivotTax_linear).sub pivotTax_linear,?_,?_,?_⟩
  · obtain ⟨r,old⟩ := R.allocate l ev (optimal_cap hx) (optimal_avoid hx T)
    unfold F C
    rw [R.old_credit l ev hx px he old,R.routed_charge l ev hx px he miss old,
      P.billed_old a b l pay,P.pivotTax_all a b (fun K h => (out.1 K h).2.1),
      P.pivotTax_zero a b (fun K h => (out.2 K h).2)]
    ring
  · unfold F C
    rw [P.pivotTax_zero a b (fun K h => (out.1 K h).2.2),P.pivotTax_all a b
      (fun K h => (P.chordOf_spec l (mem_charged.mp (out.2 K h).1).1).2)]
    linarith only [R.billed_new (M := x.1) l ev he pay]
  intro X h room
  exact R.billed_deduct l ev he pay out (off X h) room (loss X h)

end TriangleFree.Forest.Model
